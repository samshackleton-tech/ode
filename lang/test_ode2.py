#!/usr/bin/env python3
"""Causal end-to-end tests for the Ode 2.0 front end (Layers 0-1: `ode2_parse`, `ode2_proto`,
`ode2_type`, `ode2_lower`) across both `x86_64` and `arm64` in both Lean `accord-verify-lean` and Rust
`accord-verify-rust` (`ODE_PROOF_CACHE=0`).

Covers every feature of the Ode 2.0 front end:
  1. `all_zero`: typed `spec fn` + `extern "C" fn` + `[]vartime u8` + `-> vartime bool` + `stack(0)`.
  2. Multi-strided `[4]u32` (`le_bytes(4, ...)`) with several arrays in the frame.
  3. Indexed `record Fe[B: nat]` + `Fe[B]` / `out Fe[B]` + oblivious default + in-place
     `mut [4]u32` with `old(x)` and `u32x4` SIMD vector ops.
  4. `frame(x86_64) var st: DecodeState` (0 GPRs on x86_64, GPRs on arm64, identical `.acc` ID),
     combined `out` + scalar return (`result`), Post-ABI `calling { preserves_all }`, and `*%`.
  5. Contracted `inline fn` higher-order lambdas (`return`-in-loop refusal).
  6. Exhaustive negative checks: Option 1A punctuation, totality (`decreases`), silent narrowing vs.
     branch narrowing, capability exclusivity/aliasing, `out` read refusal, write refusal,
     `old(...)` misuse, trace-boundary leak, removed-surface refusals, and verifier refusal on wrong postconditions.
"""
import itertools
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "core"), os.path.join(ROOT, "arm64")):
    if p not in sys.path:
        sys.path.insert(0, p)

import delivered
import ode_audit
from elf_fixture import changed as altered, put_proof
import ode_canon
import ode_unified
import ode2_parse
import ode2_proto
import ode2_type
import ode2_lower

ARCHES = ("x86_64", "arm64")
VERIFIER = "both"


def _pack_both(src, fn_name, check_same_id=True, *, require_each=False):
    ids = {}
    results = {}
    for target in ARCHES:
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, f"{fn_name}.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            search = {} if require_each else None
            res = ode_audit.pack_verified(
                p,
                out_obj=os.path.join(td, "t.o"),
                fn_name=fn_name,
                target=target,
                verifier=VERIFIER,
                search=search,
            )
            assert res.get("verdict") == "shown", f"{fn_name} ({target}): {res}"
            vmap = res.get("verifiers") or {}
            assert vmap.get("lean", {}).get("ok") is True, f"accord-verify-lean failed: {vmap}"
            assert vmap.get("rust", {}).get("ok") is True, f"accord-verify-rust failed: {vmap}"
            sym = res.get("symbol", "")
            assert sym.startswith("accord_") and len(sym) == 59, sym
            if require_each:
                proof = delivered.proof_of(os.path.join(td, 't.o'))
                assert b't each' in proof.splitlines(), (fn_name, target)
                probes = [e for t in search[sym]['attempts'] for e in t['events']
                          if e['end'] == 't each' and e['reply'] != 'probe stopped']
                assert len(probes) == 1, (fn_name, target, probes)
            ids[target] = sym
            results[target] = res
    if check_same_id:
        assert ids["x86_64"] == ids["arm64"], f"cross-target .acc IDs differed: {ids}"
    return results


class TestOde2EndToEnd(unittest.TestCase):
    def test_01_all_zero_showcase_dual_isa_dual_verified(self):
        src = """
spec fn zeros_from(a: []u8, i: nat) -> bool
    decreases a.len - i
{
    if i >= a.len { true }
    else if a[i] != 0 { false }
    else { zeros_from(a, i + 1) }
}

extern "C" fn all_zero(a: []vartime u8) -> vartime bool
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

    def test_02_parallel_arrays_and_multi_strided_frameruns(self):
        src = """
spec fn rank_start(k: u64, i: nat) -> u32 { u32((k + i) & 0xffffffff) }
spec fn rank_off(k: u64, i: nat) -> u32 { u32((k + i + 10) & 0xffffffff) }
spec fn expected_out(k: u64) -> [4]u32 {
    [u32((rank_start(k, i) + rank_off(k, i)) & 0xffffffff) for i in 0..4]
}

fn fill_u32s(out dst: [4]u32, k: vartime u64)
    requires k < 1000
    ensures dst == [rank_start(k, i) for i in 0..4]
{
    for i in 0..4
        invariant dst[0..i] == [rank_start(k, j) for j in 0..i]
    {
        dst[i] := u32(k + i)
    }
}

fn fill_offs(out dst: [4]u32, k: vartime u64)
    requires k < 1000
    ensures dst == [rank_off(k, i) for i in 0..4]
{
    for i in 0..4
        invariant dst[0..i] == [rank_off(k, j) for j in 0..i]
    {
        dst[i] := u32(k + i + 10)
    }
}

extern "C" fn parallel_rank_sum(out dst: [4]u32, k: vartime u64)
    requires k < 1000
    ensures dst == expected_out(k)
    stack(128)
{
    var starts: [4]vartime u32
    var sym_offs: [4]vartime u32
    fill_u32s(out starts, k)
    fill_offs(out sym_offs, k)
    for i in 0..4
        invariant dst[0..i] == expected_out(k)[0..i]
    {
        let a = starts[i]
        let b = sym_offs[i]
        dst[i] := u32(a + b)
    }
}
"""
        _pack_both(src, "parallel_rank_sum", check_same_id=True)

    def test_03_indexed_struct_fe_and_inplace_mut_simd_strong_update(self):
        src_fe = """
const MASK51: u64 = 0x7ffffffffffff

record Fe[B: nat] {
    l0: u64 in 0..B,
    l1: u64 in 0..B,
}

extern "C" fn fe_add(out dst: Fe[(1 << 54)], a: Fe[(1 << 51)], b: Fe[(1 << 51)])
    ensures dst.l0 == (a.l0 +% b.l0),
            dst.l1 == (a.l1 +% b.l1)
    stack(0)
{
    dst.l0 := a.l0 +% b.l0
    dst.l1 := a.l1 +% b.l1
}

extern "C" fn fe_carry_out(out dst: Fe[(1 << 51)], x: Fe[(1 << 54)])
    ensures dst.l0 == (x.l0 & MASK51),
            dst.l1 == ((x.l1 +% (x.l0 >> 51)) & MASK51)
    stack(0)
{
    let c0 = x.l0 >> 51
    dst.l0 := x.l0 & MASK51
    dst.l1 := (x.l1 +% c0) & MASK51
}
"""
        _pack_both(src_fe, "fe_add", check_same_id=True)
        _pack_both(src_fe, "fe_carry_out", check_same_id=True)

        # In-place `mut [4]u32` with `old(x)` and `u32x4` SIMD vector ops!
        src_mut = """
spec fn add4_spec(x: [4]u32, y: [4]u32) -> [4]u32 {
    [x[0] +% y[0], x[1] +% y[1], x[2] +% y[2], x[3] +% y[3]]
}

extern "C" fn add4_inplace(mut x: [4]u32, y: [4]u32)
    ensures x == add4_spec(old(x), y)
    stack(0)
{
    for x86_64 needs(avx) {
        let vx: u32x4 = x.u32x4(0)
        let vy: u32x4 = y.u32x4(0)
        x.u32x4(0) := vx +% vy
    }
    for arm64 {
        let vx: u32x4 = x.u32x4(0)
        let vy: u32x4 = y.u32x4(0)
        x.u32x4(0) := vx +% vy
    }
}
"""
        # `x86_64` declares `needs(avx)` for `u32x4`, whereas `arm64` uses baseline NEON.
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

record DecodeState {
    acc: u64,
    cnt: vartime u64 in 0..=8,
}

fn xxh_round(acc: u64, lane: u64) -> u64
    ensures result == xxh_step(acc, lane)
    calling { preserves_all }
{
    let prod = lane *% PRIME64_1
    return acc +% prod
}

extern "C" fn frame_decode_mini(out dst: [8]u8, seed: u64, lane: u64) -> u64
    ensures result == xxh_step(seed, lane),
            dst == [out_byte(seed, i) for i in 0..8]
    stack(128)
{
    frame(x86_64) var st: DecodeState
    st.acc := xxh_round(seed, lane)
    st.cnt := 0
    for i in 0..8
        invariant dst[0..i] == [out_byte(seed, j) for j in 0..i]
    {
        dst[i] := u8(seed +% i)
    }
    return st.acc
}
"""
        # 1. Verify BOTH ISAs + BOTH verifiers + cross-target identical `.acc` ID.
        _pack_both(src, "frame_decode_mini", check_same_id=True)

        # 2. Verify Post-ABI `calling { preserves_all }` on `xxh_round` actually preserves ALL
        # non-return caller-saved GPRs on x86_64 (rdi, rsi, rdx, rcx, r8, r9, r10, r11, rbx..r15).
        parsed_x86 = ode_unified.parse_unified(src, "s4.ode", target="x86_64")
        parsed_arm = ode_unified.parse_unified(src, "s4.ode", target="arm64")
        im_x86 = parsed_x86["fns_by_name"]["xxh_round"]["impls"]["x86_64"]
        call_txt = im_x86.get("calling_text") or ""
        for reg in ("rdi", "rsi", "rdx", "rcx", "r8", "r9", "r10", "r11", "rbx", "rbp", "r12", "r13", "r14", "r15"):
            self.assertIn(reg, call_txt, f"preserves_all missed {reg} in:\n{call_txt}")
        # 3. Verify `frame(x86_64) var st: DecodeState` lowers directly to `hl_ast.LetStmt(on_stack=True)`
        # on x86_64 and `on_stack=False` on arm64 (ZERO pre-2.0 text intermediate!).
        x86_st = [s for s in parsed_x86["fns_by_name"]["frame_decode_mini"]["impls"]["x86_64"]["stmts"] if getattr(s, "name", "") == "st__acc"]
        arm_st = [s for s in parsed_arm["fns_by_name"]["frame_decode_mini"]["impls"]["arm64"]["stmts"] if getattr(s, "name", "") == "st__acc"]
        self.assertTrue(x86_st and x86_st[0].on_stack is True)
        self.assertTrue(arm_st and arm_st[0].on_stack is False)

    def test_05_contracted_inline_lambda(self):
        src = """
inline fn apply_twice(x: u64, f: inline fn(v: u64) -> u64 ensures result == v +% 1) -> u64
    ensures result == x +% 2
{
    let a = f(x)
    return f(a)
}

extern "C" fn test_lambda(x: u64) -> u64
    ensures result == x +% 2
    stack(0)
{
    return apply_twice(x, inline fn(v: u64) -> u64 { v +% 1 })
}
"""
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

        # 2. Removed surface syntax is refused loudly with actionable messages.
        for label, bad, want in (
            ("proto", "proto Base { fn f(x: u64) -> u64 ensures result == x { return x } }", "removed"),
            ("mixin", "mixin Fast on Base { fn f(x: u64) -> u64 ensures result == x { return x } }", "removed"),
            ("module_fix", "module M = fix(Base)", "removed"),
            ("override", "override fn f(x: u64) -> u64 ensures result == x { return x }", "removed"),
            ("vartime_fn", 'extern "C" vartime fn f(x: u64) -> u64 ensures result == x stack(0) { return x }', "removed"),
            ("vartime_inline_fn", "vartime inline fn f(x: u64) -> u64 { return x }", "removed"),
            ("drop_stmt", "fn f(x: u64) -> u64 ensures result == x stack(0) { let y = x\n drop y\n return x }", "removed"),
            ("strong_update", "fn f(mut p: [4]u8 ~> [4]u8) ensures p == old(p) stack(0) { return }", "removed"),
            ("named_return", "fn f(x: u64) -> (r: u64) ensures r == x stack(0) { return x }", "removed"),
            ("let_out", "fn f(x: u64) -> u64 ensures result == x stack(0) { let out = x\n return x }", "reserved"),
        ):
            with self.subTest(removed=label):
                with self.assertRaisesRegex(ode2_parse.Ode2ParseErr, want):
                    ode2_parse.parse_ode2(bad, f"removed_{label}.ode")

        # 2b. Source `budget { ... }` inside `asm` and implicit SoA `[N]Record` are refused loudly.
        bad_budget = '''
extern "C" fn b(x: u64) -> u64 ensures result == x stack(0) {
    for x86_64 asm {
        budget { max_bytes 64 }
        mov rax, rdi
        ret
    }
}
'''
        import odec
        with tempfile.TemporaryDirectory() as td:
            bp = os.path.join(td, "bad_budget.ode")
            with open(bp, "w", encoding="utf-8") as f:
                f.write(bad_budget)
            with self.assertRaisesRegex(SystemExit, "budget.*removed"):
                odec.compile_info(bp, "b", target="x86_64")

        bad_soa = '''
record Pair { a: u32, b: u32 }
extern "C" fn s(out dst: [2]u32) ensures dst == [0, 0] stack(64) {
    var ps: [2]Pair
    dst[0] := 0
    dst[1] := 0
}
'''
        with self.assertRaisesRegex(ode2_type.Ode2TypeErr, "SoA"):
            ode2_type.check_module(ode2_proto.stage_file(ode2_parse.parse_ode2(bad_soa, "bad_soa.ode"), target="x86_64"))

        # 2c. Explicit `stack(...)` and `needs(...)` on `extern "C" fn` exports, and private `fn` pack refusal.
        with self.assertRaisesRegex(ode_unified.UnifiedErr, r'extern "C" fn no_stk.*must declare explicit `stack'):
            ode_unified.parse_unified(
                'extern "C" fn no_stk(x: u64) -> u64 ensures result == x { return x }\n',
                src="no_stk.ode", target="x86_64",
            )
        p_no_needs = ode_unified.parse_unified(
            'extern "C" fn no_avx(out dst: [4]u32, src: [4]u32) ensures dst == src stack(0) { dst.u32x4(0) := src.u32x4(0) }\n',
            src="no_avx.ode", target="x86_64",
        )
        self.assertIn("needs(avx)", p_no_needs["fns"][0]["impls"]["x86_64"].get("hl_err") or "")
        with tempfile.TemporaryDirectory() as td:
            pp = os.path.join(td, "priv.ode")
            with open(pp, "w", encoding="utf-8") as f:
                f.write("fn helper(x: u64) -> u64 ensures result == x { return x }\n")
            with self.assertRaisesRegex(ValueError, r'cannot pack private `fn helper`'):
                ode_audit.pack_verified(pp, os.path.join(td, "h.o"), fn_name="helper", target="x86_64")

        # 3. `return` inside runtime loop in `inline fn`
        bad_inl = """
inline fn bad(n: vartime u64) -> u64 {
    for i in 0..n { if i == 1 { return i } }
    return 0
}
"""
        with self.assertRaises(ode2_proto.Ode2ProtoErr):
            ode2_proto.stage_file(ode2_parse.parse_ode2(bad_inl, "bad_inl.ode"), target="x86_64")

        # 4. Type / capability / refinement / trace refusals
        bad_typed = [
            ("rec_spec_no_dec", "spec fn r(n: nat) -> nat { if n == 0 { 0 } else { r(n - 1) } }"),
            ("while_no_dec", 'fn f(n: vartime u64) -> u64 ensures result == 0 { var i: vartime u64 := 0\n while i < n { i := i +% 1 }\n return 0 }'),
            ("silent_narrow", "fn f(x: u64) -> u8 ensures result == u8(x) { let b: u8 = x\n return b }"),
            ("oblivious_branch", "fn f(x: u64) -> u64 ensures result == 1 { if x == 0 { return 1 }\n return 1 }"),
            ("read_out", 'fn f(out o: [4]u8) ensures o == [0 for i in 0..4] { let b = o[0]\n o[0] := b }'),
            ("write_ro", 'fn f(a: [4]u8) -> u64 ensures result == 0 { a[0] := 1\n return 0 }'),
            ("alias_mut", 'fn g(mut a: [4]u8, mut b: [4]u8) ensures a == b { a[0] := 0 }\nfn f(mut x: [4]u8) ensures x == old(x) { g(mut x, mut x) }'),
            ("old_on_ro", 'fn f(a: [4]u8) -> u64 ensures result == old(a)[0] { return a[0] }'),
            ("no_ensures", "fn f(x: u64) -> u64 { return x }"),
        ]
        for label, code in bad_typed:
            with self.subTest(case=label):
                with self.assertRaises(ode2_type.Ode2TypeErr):
                    flat = ode2_proto.stage_file(ode2_parse.parse_ode2(code, f"{label}.ode"), target="x86_64")
                    ode2_type.check_module(flat)

        # 5. Verifier refusal on wrong postcondition (both ISAs, both verifiers!)
        bad_post = """
extern "C" fn wrong_inc(x: u64) -> u64
    ensures result == x +% 2
    stack(0)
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
                        p, out_obj=os.path.join(td, "t.o"),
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

record DecodeState {{
    acc: u64,
    cnt: vartime u64 in 0..=8,
}}

extern "C" fn decode_with_xxh(out dst: [8]u8, seed: u64, lane: u64) -> u64
    ensures result == xxh.xxh64_avalanche_spec(xxh.xxh64_step(seed, lane)),
            dst == [out_byte(seed, i) for i in 0..8]
    stack(192)
{{
    frame(x86_64) var st: DecodeState
    let mixed = xxh.xxh64_mix_lane(seed, lane)
    st.acc := xxh.xxh64_avalanche(mixed)
    st.cnt := 0
    for i in 0..8
        invariant dst[0..i] == [out_byte(seed, j) for j in 0..i]
    {{
        dst[i] := u8(seed +% i)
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
                    fn_name="decode_with_xxh",
                    target=target,
                    verifier=VERIFIER,
                    stores=[os.path.join(ROOT, "std")],
                )
                self.assertEqual(res.get("verdict"), "shown", res)
                vmap = res.get("verifiers") or {}
                self.assertTrue(vmap.get("lean", {}).get("ok"))
                self.assertTrue(vmap.get("rust", {}).get("ok"))
                ids[target] = res.get("symbol")
        self.assertEqual(ids["x86_64"], ids["arm64"])


    def test_08_all_pre_2_0_syntax_refused_in_ode_and_acc(self):
        """Every pre-2.0 `.ode` and `.acc` syntax form must be refused loudly (TOOWTDI)."""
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

        pre2_acc_samples = [
            ("acc_def", "def f0(a0) { a0 }\ncontract (a0: number) { returns f0(a0)\n stack 0 }"),
            ("acc_number_returns", "contract (a0: number) { returns a0\n stack 0 }"),
            ("acc_trace_depends", "contract (a0: a1 bytes, a1: number) { returns 0\n trace depends on a0, a1\n stack 0 }"),
            ("acc_single_eq", "contract (a0: 4 bytes) { ensures a0 = [0 for i in 0..4]\n stack 0 }"),
        ]
        for label, acc in pre2_acc_samples:
            with self.subTest(pre2_acc=label):
                with self.assertRaises(ValueError):
                    ode_canon.canonicalize(acc)
                with self.assertRaises(kcheck_ode.Err):
                    kcheck_ode.Spec(acc)

        # Verify canonical `.acc` produced for Ode 2.0 contains ZERO pre-2.0 keywords!
        az = """
spec fn zeros_from(a: []u8, i: nat) -> bool
    decreases a.len - i
{
    if i >= a.len { true }
    else if a[i] != 0 { false }
    else { zeros_from(a, i + 1) }
}
extern "C" fn all_zero(a: []vartime u8) -> vartime bool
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
        self.assertIn("contract (a0: []vartime u8) -> vartime bool", txt)
        self.assertIn("ensures result == f0(a0, 0)", txt)
        self.assertIn("stack(0)", txt)
        for banned in ("def ", "returns ", "trace depends on", ": number", " then "):
            self.assertNotIn(banned, txt)

    def test_09_step1_2_security_and_soundness_fixes(self):
        """Regression lock for Step 1-2 zero-history bug & Wirth audit findings."""
        import hl_ast
        import ode2_acc
        import ode2_type
        import ode2_lower
        import ode_audit

        # 1. _extract_acc_obligations fails closed on malformed `.acc`
        with self.assertRaises(ValueError):
            ode_audit._extract_acc_obligations("contract (a0: number) { returns a0 }")

        # 2. _map_places_text must not clobber a real parameter named `x_len`
        gl = {"a0": "x_len", "a1": "x"}
        pl = ode_audit._map_places_text("fact x_len == 5\n", gl, "foo", "ode_foo", is_export=True)
        self.assertIn("a0 == 5", pl)
        self.assertNotIn("a1_len", pl)

        # 3. Duplicate `spec fn` in `.acc` rejected
        with self.assertRaises(ode2_acc.AccErr):
            ode2_acc.parse_acc_file(
                "spec fn f0(x: u64) -> u64 { x }\n"
                "spec fn f0(x: u64) -> u64 { 0 }\n"
                "contract (a0: u64) -> u64 { ensures result == f0(a0) stack(0) }\n"
            )

        # 4. Capture-avoiding _rename_tuple_var on `let` and `each` bounds
        t_let = ("let", "p", ("num", 0), ("name", "x"))
        r_let = ode2_acc._rename_tuple_var(t_let, "x", "p")
        self.assertNotEqual(r_let[1], "p")
        self.assertEqual(r_let[3], ("name", "p"))
        t_each = ("each", ("name", "i"), "i", ("num", 0), ("name", "i"))
        r_each = ode2_acc._rename_tuple_var(t_each, "i", "n")
        self.assertEqual(r_each[4], ("name", "n"))

        # 5. All illegal / silent-drop Ode 2.0 programs refused loudly
        bad_cases = [
            ("partial_struct_ensures", """
record Pair { x: u64, y: u64, }
fn f(out dst: Pair) ensures dst.x == 1 stack(0) { dst.x := 1
 dst.y := 2 }
"""),
            ("mixed_width_struct_ensures", """
record Mix { a: u8, b: u64, }
fn f(out dst: Mix) ensures dst.a == 1, dst.b == 2 stack(0) { dst.a := 1
 dst.b := 2 }
"""),
            ("dup_struct_field_ensures", """
record Pair { x: u64, y: u64, }
fn f(out dst: Pair) ensures dst.x == 1, dst.x == 2, dst.y == 3 stack(0) { dst.x := 1
 dst.y := 3 }
"""),
            ("old_in_scalar_condition", """
fn f(mut b: [4]u8) ensures b[0] == old(b[0]) stack(0) { return }
"""),
            ("nonzero_rhs_slice_inv", """
fn f(out dst: [4]u8, src: [8]u8) ensures dst == [src[i] for i in 0..4] stack(0) {
    for i in 0..4 invariant dst[0..i] == src[1..i + 1] { dst[i] := src[i] }
}
"""),
            ("multibyte_dynamic_slice", """
fn f(a: []u16) -> u64 ensures result == 0 stack(0) { return 0 }
"""),
            ("reserved_ode2_prefix", """
spec fn __ode2_elem_f(a: []u8, o: nat) -> u64 { 0 }
fn f(x: u64) -> u64 ensures result == x stack(0) { return x }
"""),
            ("u32_read_on_writeonly_out", """
fn f(out dst: [4]u8) -> u64 ensures result == 0 stack(0) { let v = dst.u32(0)
 return v }
"""),
            ("u32_store_on_readonly_ref", """
fn f(inp: [4]u8) -> u64 ensures result == 0 stack(0) { inp.u32(0) := 1
 return 0 }
"""),
            ("branch_local_trace_taint", """
fn f(c: vartime u64, k: u64) -> u64 ensures result == 0 stack(0) {
    var i: u64 := 0
    if c == 1 { i := k }
    if i == 0 { return 0 }
    return 0
}
"""),
            ("non_struct_strong_update", """
fn f(mut p: [4]u8 ~> [8]u8) ensures p == old(p) stack(0) { return }
"""),
            ("select_call_arm", """
fn g(x: u64) -> u64 ensures result == x stack(0) { return x }
fn f(c: u64, x: u64) -> u64 ensures result == x stack(0) { return select(c == 0, g(x), x) }
"""),
            ("array_local_aggregate_init", """
fn f() -> u64 ensures result == 0 stack(0) { var a: [2]u8 := [17, 23]
 return a[0] }
"""),
            ("non_pow2_disjoint", """
fn f(a: [4]u8, out b: [4]u8) requires disjoint(a, b, 3) ensures b == a stack(0) {
    for i in 0..4 invariant b[0..i] == a[0..i] { b[i] := a[i] }
}
"""),
        ]
        for label, src in bad_cases:
            with self.subTest(bad=label):
                with self.assertRaises((ode2_type.Ode2TypeErr, ode2_lower.Ode2LowerErr, ode2_acc.AccErr, ode_unified.UnifiedErr)):
                    ode_unified.parse_unified(src, src=f"bad_{label}.ode")

        # 6. A `u16` that is changed where it is: one load and one store, as for any other width
        u16_src = """
fn bump(mut dst: [2]u16)
    ensures dst == [u16(0) for i in 0..2]
    stack(0)
{
    dst[0] := dst[0] +% 1
}
"""
        low = ode2_lower.lower_ode2_source(u16_src, src="u16_bump.ode")
        stmts = low["fns"][0]["impls"]["x86_64"]["stmts"]
        self.assertEqual(len(stmts), 1)
        self.assertIsInstance(stmts[0], hl_ast.StoreStmt)
        self.assertEqual(stmts[0].width, "u16")

    def test_10_crucible19_dogfooding_fixes(self):
        """Causal regression tests for the 6 dogfooding fixes landed for Crucible 19."""
        # 1-5. Suffix `align(N)`, `frame(x86_64)` param, distinct local `buf` stack slots across loops,
        #      struct `out` callee (`sf_groups` direct + compound arg), and 9-arg private helper on x86_64/arm64.
        src = """
record Pair { a: u64, b: u64, }

spec fn pair_w(x: nat, y: nat, k: nat) -> nat {
    if k == 0 { x + y } else { x * 2 + y }
}

spec fn zero_b(k: nat) -> u8 { 0 }
spec fn z16() -> [16]u8 { [zero_b(k) for k in 0..16] }

spec fn sum9(a0: nat, a1: nat, a2: nat, a3: nat, a4: nat, a5: nat, a6: nat, a7: nat, a8: nat) -> nat {
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8
}

fn fill_pair(out dst: Pair, frame(x86_64) x: u64, y: u64)
    requires x < 1000, y < 1000
    ensures dst.a == pair_w(x, y, 0), dst.b == pair_w(x, y, 1)
    stack(128)
{
    dst.a := x + y
    dst.b := x * 2 + y
}

fn add9(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64, a8: u64) -> u64 in 0..9000
    requires a0 < 1000, a1 < 1000, a2 < 1000, a3 < 1000, a4 < 1000, a5 < 1000, a6 < 1000, a7 < 1000, a8 < 1000
    ensures result == sum9(a0, a1, a2, a3, a4, a5, a6, a7, a8)
    stack(128)
{
    return a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8
}

fn fill_z16(out dst: [16]u8)
    ensures dst == z16()
    stack(64)
{
    for i in 0..16
        invariant dst[0..i] == z16()[0..i]
    {
        dst[i] := 0
    }
}

extern "C" fn dogfood_entry(x: u64, y: u64) -> u64
    requires x < 500, y < 500
    ensures result == (pair_w(x, y, 0) % 4096) + (pair_w(x, y, 1) % 4096) + sum9(x, y, 1, 2, 3, 4, 5, 6, 7) + zero_b(0) + zero_b(1)
    stack(512)
{
    var p: Pair
    fill_pair(out p, x, y)
    var b1: [16]u8 align(16)
    fill_z16(out b1)
    var acc: u64 := b1[1]
    for k in 0..2
        invariant acc <= 255
        invariant acc == zero_b(1)
    {
        var b2: [16]u8 align(16)
        fill_z16(out b2)
        acc := b2[1]
    }
    let s: u64 = add9(x, y, 1, 2, 3, 4, 5, 6, 7)
    let pa: u64 = p.a & 4095
    let pb: u64 = p.b & 4095
    return pa + pb + s + b1[0] + acc
}
"""
        _pack_both(src, "dogfood_entry")

        # 6. Cross-module error reporting names the imported module, not the root caller.
        with tempfile.TemporaryDirectory() as td:
            for lbl, dep_body in (
                ("type_err", "fn bad_dep(x: u64) -> u64 ensures result == x stack(0) { if x == 0 { return 0 }\n return x }\n"),
                ("lower_err", "fn h(x: u64) -> u64 ensures result == x stack(0) { return x }\nfn bad_dep(x: u64) -> u64 ensures result == x stack(0) { return h(x) & 15 }\n"),
            ):
                with self.subTest(cross_mod=lbl):
                    dep_p = os.path.join(td, f"bad_dep_{lbl}.ode")
                    with open(dep_p, "w", encoding="utf-8") as f:
                        f.write(dep_body)
                    h_dep = ode_canon.blake3_b32(dep_body.encode("utf-8"))
                    root_src = f'use d = "{h_dep}"\nextern "C" fn caller(x: u64) -> u64 ensures result == x stack(0) {{ return d.bad_dep(x) }}\n'
                    with self.assertRaises(ode_unified.UnifiedErr) as cm:
                        parsed = ode_unified.parse_unified(root_src, src="root_caller.ode", stores=[td], target="x86_64")
                        ode_unified.target_source_view(parsed, "x86_64", src="root_caller.ode")
                    self.assertIn(f"bad_dep_{lbl}.ode", str(cm.exception))
                    self.assertNotIn("root_caller.ode", str(cm.exception))

    def test_11_crucible19_postmortem_fixes(self):
        """Causal regression tests for every Crucible 19 postmortem compiler/diagnostic fix."""
        # 1. Named constants in `requires`, nested `select`, prefix comprehension with named-spec `ensures`,
        #    `out` struct trace cleanliness, `inline fn` `&`/`out` struct args, fixed-array -> slice coercion,
        #    and `ensures result < K` refinement folding — dual-ISA, dual-verifier `shown`.
        src = """
const LIM: u64 = 100
record Pair { a: u64, b: u64, }

spec fn pair_w(x: nat, k: nat) -> nat { if k == 0 { x + 1 } else { x + 2 } }
spec fn zbyte(i: nat) -> u8 { 0 }
spec fn zeros16() -> [16]u8 { [zbyte(i) for i in 0..16] }
spec fn first_byte(b: []u8) -> nat { b[0] }

inline fn copy_pair(out dst: Pair, src: Pair) {
    dst.a := src.a
    dst.b := src.b
}

fn fill_pair(out dst: Pair, x: vartime u64) -> vartime u64
    requires x <= LIM
    ensures dst.a == pair_w(x, 0), dst.b == pair_w(x, 1), result == 1, result < 4
    stack(64)
{
    dst.a := x + 1
    dst.b := x + 2
    return 1
}

fn read_first(buf: []vartime u8) -> vartime u64 in 0..256
    requires buf.len >= 1
    ensures result == first_byte(buf)
    stack(32)
{
    return buf[0]
}

fn nested_sel(c: u64, x: u64) -> u64
    requires x <= 2 * LIM
    ensures result == if c == 0 { x } else if c == 1 { x + 1 } else { x + 2 }
    stack(0)
{
    return select(c == 0, x, select(c == 1, x + 1, x + 2))
}

fn fill_zeros16(out dst: [16]u8)
    ensures dst == zeros16()
    stack(64)
{
    for i in 0..16
        invariant dst[0..i] == [0 for j in 0..i]
    {
        dst[i] := 0
    }
}

extern "C" fn c19_all_fixes(out dst: [16]u8, fixed_in: [16]vartime u8, x: vartime u64) -> vartime u64
    requires x <= LIM
    ensures dst == zeros16(), result == (pair_w(x, 0) % 4096) + (pair_w(x, 1) % 4096) + 1
    stack(512)
{
    frame(x86_64) var p: Pair
    let ok = fill_pair(out p, x)
    var q: Pair
    copy_pair(out q, p)
    var scratch: [16]vartime u8 align(16)
    fill_zeros16(out scratch)
    for i in 0..16
        invariant dst[0..i] == [0 for j in 0..i]
    {
        dst[i] := 0
    }
    let fb: vartime u64 = read_first(fixed_in)
    let sb: vartime u64 = scratch[0]
    let nv: u64 = nested_sel(0, x)
    let qa: vartime u64 = q.a & 4095
    let qb: vartime u64 = q.b & 4095
    if ok == 1 && qa >= 1 && nv <= LIM && fb < 256 && sb < 256 {
        return qa + qb + ok
    }
    return qa + qb + ok
}
"""
        _pack_both(src, "c19_all_fixes")

        # 2. Negative regressions: mismatched prefix bounds,
        #    field/spec-call in `requires`, `stack(arch)` in Ode 2.0, `const` without type,
        #    `for arm64` before `{`, oblivious `out` struct taint, and real call in `select` arm.
        neg_cases = [
            (
                "mismatched_prefix_bound",
                """
spec fn zeros16() -> [16]u8 { [0 for i in 0..16] }
fn f(out dst: [16]u8) ensures dst == zeros16() stack(0) {
    for i in 0..16 invariant dst[0..i] == [0 for j in 0..16] { dst[i] := 0 }
}
""",
                "must match left slice bound",
            ),
            (
                "missing_ret_ensures",
                """
fn f(out dst: [8]u8) -> u64 ensures dst == [0 for i in 0..8] stack(0) {
    for i in 0..8 invariant dst[0..i] == [0 for j in 0..i] { dst[i] := 0 }
    return 0
}
""",
                "must declare `ensures result == EXPR`",
            ),
            (
                "stack_local_rejected",
                """
fn f() -> u64 ensures result == 0 stack(0) { stack(arm64) var x: u64 := 0\n return x }
""",
                "use `frame`",
            ),
            (
                "stack_param_rejected",
                """
fn f(stack(x86_64) x: u64) -> u64 ensures result == x stack(0) { return x }
""",
                "use `frame`",
            ),
            (
                "const_missing_type",
                """
const M = 42
fn f() -> u64 ensures result == 0 stack(0) { return 0 }
""",
                "const M: u64",
            ),
            (
                "for_arch_before_body",
                """
fn f() -> u64 ensures result == 0 stack(0) for arm64 { return 0 }
""",
                "expected `{` to start function body",
            ),
            (
                "oblivious_out_struct_stays_oblivious",
                """
record Pair { a: u64, b: u64, }
spec fn pw(x: nat, k: nat) -> nat { x }
fn mk(out dst: Pair, k: u64) ensures dst.a == pw(k, 0), dst.b == pw(k, 1) stack(0) { dst.a := k
 dst.b := k }
fn f(k: u64) -> u64 ensures result == 0 stack(64) {
    var p: Pair
    mk(out p, k)
    if p.a == 0 { return 0 }
    return 0
}
""",
                "non-trace value(s): p",
            ),
            (
                "select_real_call_names_callee",
                """
fn h(x: u64) -> u64 ensures result == x stack(0) { return x }
fn f(c: u64, x: u64) -> u64 ensures result == x stack(0) { return select(c == 0, h(x), x) }
""",
                "`h(...)`",
            ),
        ]
        for label, bad_src, want_sub in neg_cases:
            with self.subTest(neg=label):
                with self.assertRaises((ode2_parse.Ode2ParseErr, ode2_type.Ode2TypeErr, ode2_lower.Ode2LowerErr, ode_unified.UnifiedErr)) as cm:
                    ode_unified.parse_unified(bad_src, src=f"neg_{label}.ode")
                self.assertIn(want_sub, str(cm.exception))

    def test_12_crucible20_postmortem_fixes(self):
        """Causal regression tests for every Crucible 20 postmortem prover, compiler, and diagnostic fix."""
        # 1. Held arithmetic leaf (`u24_le`) + `(w >> 1) & 3` branch, heterogeneous struct-field unwrapping
        #    (`__ode2_elem_*` inside recursive-spec caller), `callee_ret_specs` + `pure_aliases` across
        #    `if n == 0 { for ... }`, boolean comparison in `ensures result == (A == B)` + `return a[0] == 0`,
        #    and stable scalar local capture in loop prefix comprehension — dual-ISA, dual-verifier `shown`.
        src = """
record Hdr { ok: u64, off: u64, }

spec fn u24_le(a: []u8, p: nat) -> nat {
    a[p] + a[p + 1] * 256 + a[p + 2] * 65536
}

spec fn hdr_ok(a: []u8, n: nat) -> nat { if n >= 3 { 1 } else { 0 } }
spec fn hdr_off(a: []u8, n: nat) -> nat { if n >= 3 { 3 } else { 0 } }
spec fn is_zero0(a: []u8) -> nat { if a[0] == 0 { 1 } else { 0 } }

spec fn walk_spec(a: []u8, n: nat, p: nat) -> nat
    decreases n - p
{
    if p + 3 > n { 0 }
    else if (u24_le(a, p) / 2) % 4 == 0 {
        if u24_le(a, p) % 2 == 1 { 1 + u24_le(a, p) / 8 }
        else { walk_spec(a, n, p + 3) }
    } else { 0 }
}

spec fn top_want(a: []u8, n: nat) -> nat {
    if hdr_ok(a, n) == 0 { 999 }
    else { walk_spec(a, n, hdr_off(a, n)) }
}

fn read24(a: []vartime u8, p: vartime u64) -> vartime u64 in 0..16777216
    requires a.len <= 64, p + 3 <= a.len
    ensures result == u24_le(a, p)
    stack(64)
{
    return a[p] + a[p + 1] * 256 + a[p + 2] * 65536
}

fn parse_hdr(out h: Hdr, a: []vartime u8)
    requires a.len <= 64
    ensures h.ok == hdr_ok(a, a.len), h.off == hdr_off(a, a.len)
    stack(64)
{
    if a.len >= 3 {
        h.ok := 1
        h.off := 3
        return
    }
    h.ok := 0
    h.off := 0
}

fn first_is_zero(a: []vartime u8) -> vartime bool
    requires a.len >= 1, a.len <= 64
    ensures result == (is_zero0(a) == 1)
    stack(64)
{
    return a[0] == 0
}

fn walk_fn(a: []vartime u8, start: vartime u64) -> vartime u64 in 0..2097153
    requires a.len <= 64
    ensures result == walk_spec(a, a.len, start)
    stack(256)
{
    if start > a.len { return 0 }
    var p: u64 := start
    while p + 3 <= a.len
        invariant p <= a.len, walk_spec(a, a.len, start) == walk_spec(a, a.len, p)
        decreases a.len - p
    {
        let w = read24(a, p)
        let kind = (w >> 1) & 3
        let count = w >> 3
        if kind == 0 {
            if (w & 1) == 1 { return 1 + count }
            p := p + 3
        } else {
            return 0
        }
    }
    return 0
}

fn fill_const(out dst: [8]u8, a: []vartime u8) -> vartime u64
    requires a.len >= 1, a.len <= 64
    ensures dst == [3 for j in 0..8], result == top_want(a, a.len)
    stack(512)
{
    var h: Hdr
    parse_hdr(out h, a)
    let k: vartime u64 = 3
    for i in 0..8
        invariant dst[0..i] == [k for j in 0..i]
    {
        dst[i] := k
    }
    if h.ok == 0 { return 999 }
    let z: vartime bool = first_is_zero(a)
    let _z: u64 = select(z == true, 1, 0)
    let ans: vartime u64 = walk_fn(a, h.off)
    return ans
}

extern "C" fn c20_entry(out dst: [8]u8, a: []vartime u8) -> vartime u64
    requires a.len >= 1, a.len <= 64
    ensures dst == [3 for j in 0..8], result == top_want(a, a.len)
    stack(1024)
{
    return fill_const(dst, a)
}
"""
        _pack_both(src, "c20_entry")

        # 2. Inline `if` statement without `else` parses cleanly inside `inline fn`
        inl_src = """
inline fn early_zero(x: vartime u64) -> vartime u64 {
    if x == 0 { return 0 }
    return x
}
fn use_inl(x: vartime u64) -> vartime u64 ensures result == x stack(0) {
    if x == 0 { return 0 }
    return x
}
"""
        ode2_parse.parse_ode2(inl_src, src="inl_if.ode")

        # 3. Negative diagnostics: duplicate `ensures result == ...`, malformed BLAKE3 digest, runtime IfExpr.
        neg_cases = [
            (
                "dup_result_ensures",
                """
fn f(x: u64) -> u64
    ensures result == x, result == x + 0
    stack(0)
{ return x }
""",
                "duplicate `ensures result == ...`",
            ),
            (
                "digest_typo_len50",
                'use spec = "eqpsk5shpjbw5h2a6s6zdtjtgwcfdbsg3i4u4e53tio43tezra"\nfn f() -> u64 ensures result == 0 stack(0) { return 0 }\n',
                "named by its hash, 52 characters that `ode hash FILE` prints; this has 50",
            ),
            (
                "runtime_if_expr_msg",
                """
fn f(c: vartime u64) -> u64
    ensures result == if c == 0 { 1 } else { 2 }
    stack(0)
{
    let y: u64 = if c == 0 { 1 } else { 2 }
    return y
}
""",
                "cannot be used as a runtime value expression",
            ),
        ]
        for label, bad_src, want_sub in neg_cases:
            with self.subTest(neg=label):
                with self.assertRaises((ode2_parse.Ode2ParseErr, ode2_type.Ode2TypeErr, ode2_lower.Ode2LowerErr, ode_unified.UnifiedErr)) as cm:
                    ode_unified.parse_unified(bad_src, src=f"neg_{label}.ode")
                self.assertIn(want_sub, str(cm.exception))

    def test_13_crucible21_postmortem_fixes(self):
        """Causal regression tests for every Crucible 21 postmortem prover, compiler, and diagnostic fix."""
        # 1. `ensures out == le_bytes(8, [...])` (return + load from the caller's array), flattened local struct
        #    fields in loop `invariant`, declared `const` inside loop `invariant`, `let mix = ...`,
        #    `[8]u8` comprehension `spec fn` using `src.len` (for reads of an array at a place that is no number),
        #    and `inline fn` `mut`/`out` indexed store — dual-ISA, dual-verifier `shown`.
        src = """
const LIM: u64 = 10

record Pair { a: u64, b: u64, }

spec fn part2(x: nat, y: nat, i: nat) -> nat { if i == 0 { x } else { y } }
spec fn byte_at(s: []u8, n: nat, j: nat) -> nat { if j < n { s[j] } else { 0 } }
spec fn copy8_spec(s: []u8) -> [8]u8 { [byte_at(s, s.len, j) for j in 0..8] }
spec fn c21_want(s: []u8, n: nat, idx: nat) -> nat { (byte_at(s, n, idx) + 5) +% part2(2, 3, 0) }

inline fn set_first(mut dst: [8]u8, v: u64) {
    dst[0] := v & 255
}

fn pack_le(out dst: [16]u8, x: vartime u64, y: vartime u64)
    requires x <= LIM, y <= LIM
    ensures dst == le_bytes(8, [part2(x, y, i) for i in 0..2])
    stack(64)
{
    dst.u64(0) := x
    dst.u64(8) := y
}

fn fill_copy8(out dst: [8]u8, s: []vartime u8)
    requires s.len <= 8
    ensures dst == copy8_spec(s)
    stack(64)
{
    for j in 0..8
        invariant dst[0..j] == copy8_spec(s)[0..j]
    {
        if j < s.len { dst[j] := s[j] } else { dst[j] := 0 }
    }
}

fn get_p0(x: vartime u64, y: vartime u64) -> vartime u64
    requires x <= LIM, y <= LIM
    ensures result == part2(x, y, 0)
    stack(128)
{
    var packed: [16]vartime u8 align(8)
    pack_le(out packed, x, y)
    return packed.u64(0)
}

extern "C" fn c21_entry(s: []vartime u8, idx: vartime u64) -> vartime u64
    requires s.len >= 1, s.len <= 8, idx < 8
    ensures result == c21_want(s, s.len, idx)
    stack(512)
{
    let mix: vartime u64 = get_p0(2, 3)
    frame(x86_64) var st: Pair
    st.a := 5
    st.b := 0
    for k in 0..2
        invariant st.a == 5, st.a <= LIM, st.b == k
    {
        st.b := st.b + 1
    }
    var tmp: [8]vartime u8 align(8)
    fill_copy8(out tmp, s)
    let b: vartime u64 = tmp[idx]
    var scratch: [8]vartime u8 align(8)
    set_first(mut scratch, b)
    return (b + st.a) +% mix
}
"""
        _pack_both(src, "c21_entry")

        # 2. Negative tests: local buffer in prefix comprehension, `-> ()`, read-only `&` passed to `out` inline fn
        neg_cases = [
            (
                "local_buf_in_prefix_comp",
                """
fn f(out dst: [8]u8) ensures dst == [0 for i in 0..8] stack(64) {
    var buf: [8]u8
    for i in 0..8 invariant dst[0..i] == [buf[j] for j in 0..i] { dst[i] := 0 }
}
""",
                "captures local buffer/record buf",
            ),
            (
                "arrow_unit_ret",
                """
fn f() -> () ensures result == 0 stack(0) { return }
""",
                "omit `-> ()`",
            ),
            (
                "inline_ro_to_out",
                """
inline fn wr(out d: [8]u8) { d[0] := 0 }
fn f(s: [8]u8) -> u64 ensures result == 0 stack(0) { wr(s)
 return 0 }
""",
                "cannot mutate read-only parameter `s`",
            ),
        ]
        for label, bad_src, want_sub in neg_cases:
            with self.subTest(neg=label):
                with self.assertRaises((ode2_parse.Ode2ParseErr, ode2_proto.Ode2ProtoErr, ode2_type.Ode2TypeErr, ode2_lower.Ode2LowerErr, ode_unified.UnifiedErr)) as cm:
                    ode_unified.parse_unified(bad_src, src=f"neg_{label}.ode")
                self.assertIn(want_sub, str(cm.exception))

    def test_14_crucible22_postmortem_fixes(self):
        """Causal regression tests for every Crucible 22 postmortem lowering, serializer, and diagnostic fix."""
        # 1. `spec fn` with `let` binding (statement.py sexp `let`) + x86-64 large-mask `& 2^51-1`
        #    inside a nested select/store without exhausting the 3-register x86-64 scratch pool.
        src = """
const M51: u64 = 2251799813685247

spec fn let_mask(x: nat, y: nat, c: nat) -> nat {
    let a = x % 2251799813685248
    let b = y % 2251799813685248
    if c == 1 { a + b } else { a }
}

extern "C" fn c22_entry(out dst: [8]u8, x: u64, y: u64, c: u64) -> u64
    ensures dst == le_bytes(8, [let_mask(x, y, c) for i in 0..1]),
            result == let_mask(x, y, c)
    stack(64)
{
    let r: u64 = select(c == 1, (x & M51) + (y & M51), x & M51)
    dst.u64(0) := r
    return r
}
"""
        _pack_both(src, "c22_entry")

        # 2. Negative diagnostics: void fn with `ensures result == ...`, `.u8(i)` method, store-value call wording
        neg_cases = [
            (
                "void_fn_with_result_ensures",
                "fn f(x: u64) ensures result == x stack(0) { return }",
                "omits a return type",
            ),
            (
                "dot_u8_method",
                'fn f(s: [4]u8) -> u64 ensures result == s[0] stack(0) { return s.u8(0) }',
                "use byte indexing `s[0]`",
            ),
            (
                "for_nonlinear_hi",
                'fn f(s: [4]vartime u8) -> u64 ensures result == 0 stack(0) { for i in 0..s[0] { } return 0 }',
                "upper bound is not a loop-invariant linear expression",
            ),
        ]
        for label, bad_src, want_sub in neg_cases:
            with self.subTest(neg=label):
                with self.assertRaises((ode2_parse.Ode2ParseErr, ode2_type.Ode2TypeErr, ode2_lower.Ode2LowerErr, ode_unified.UnifiedErr)) as cm:
                    doc = ode_unified.parse_unified(bad_src, src=f"neg_{label}.ode")
                    for fn_r in doc["fns"]:
                        for im in fn_r["impls"].values():
                            if im.get("hl_err"):
                                raise ode_unified.UnifiedErr(im["hl_err"])
                self.assertIn(want_sub, str(cm.exception))

    def test_15_strided_struct_frame_chaining(self):
        """Causal regression tests for arrays of elements of 1, 2, 4 or 8 bytes passed as `Struct`
        from the frame to the frame, from the frame to the caller's array, and from the frame to a
        callee that gives a number, verified in BOTH
        Lean (`accord-verify-lean`) and Rust (`accord-verify-rust`) on x86-64 and arm64."""
        src = """
record Pair { w0: u64, w1: u64 }

spec fn pair_raw(u: [16]u8, i: nat) -> nat {
    if i == 0 {
        u[0] + 256 * u[1] + 65536 * u[2] + 16777216 * u[3]
        + 4294967296 * u[4] + 1099511627776 * u[5] + 281474976710656 * u[6] + 72057594037927936 * u[7]
    } else {
        u[8] + 256 * u[9] + 65536 * u[10] + 16777216 * u[11]
        + 4294967296 * u[12] + 1099511627776 * u[13] + 281474976710656 * u[14] + 72057594037927936 * u[15]
    }
}

spec fn pair_mix(a0: nat, a1: nat, b0: nat, b1: nat, i: nat) -> nat {
    if i == 0 { (a0 % 65536) + (b0 % 65536) } else { (a1 % 65536) + (b1 % 65536) }
}

spec fn pair_decode(u: [16]u8, i: nat) -> nat {
    pair_mix(pair_raw(u, 0), pair_raw(u, 1), 0, 0, i)
}

fn load_pair(out o: Pair, u: [16]u8)
    ensures o.w0 == pair_raw(u, 0), o.w1 == pair_raw(u, 1)
    stack(32)
{
    o.w0 := u.u64(0)
    o.w1 := u.u64(8)
}

fn zero_pair(out o: Pair)
    ensures o.w0 == 0, o.w1 == 0
    stack(32)
{
    o.w0 := 0
    o.w1 := 0
}

fn mix_pair(out o: Pair, a: Pair, b: Pair)
    ensures o.w0 == pair_mix(a.w0, a.w1, b.w0, b.w1, 0),
            o.w1 == pair_mix(a.w0, a.w1, b.w0, b.w1, 1)
    stack(32)
{
    o.w0 := (a.w0 & 65535) + (b.w0 & 65535)
    o.w1 := (a.w1 & 65535) + (b.w1 & 65535)
}

fn sum_pair_low(a: Pair) -> u64
    ensures result == (a.w0 % 65536) + (a.w1 % 65536)
    stack(32)
{
    return (a.w0 & 65535) + (a.w1 & 65535)
}

// Path 1: local frame -> local frame -> copy out (`frameRunOf` + `filled` `hasSeqHeld` + `specGoal`)
extern "C" fn chain_via_local(out o: Pair, u: [16]u8)
    ensures o.w0 == pair_decode(u, 0), o.w1 == pair_decode(u, 1)
    stack(128)
{
    frame var a: Pair
    frame var z: Pair
    frame var t: Pair
    load_pair(a, u)
    zero_pair(z)
    mix_pair(t, a, z)
    o.w0 := t.w0
    o.w1 := t.w1
}

// Path 2: local frame -> caller output directly (compared element by element)
extern "C" fn chain_direct_out(out o: Pair, u: [16]u8)
    ensures o.w0 == pair_decode(u, 0), o.w1 == pair_decode(u, 1)
    stack(128)
{
    frame var a: Pair
    frame var z: Pair
    load_pair(a, u)
    zero_pair(z)
    mix_pair(o, a, z)
}

// Path 3: local frame -> scalar callee (`calleeEnv` with strided `.seq`)
extern "C" fn chain_scalar(u: [16]u8) -> u64
    ensures result == (pair_raw(u, 0) % 65536) + (pair_raw(u, 1) % 65536)
    stack(128)
{
    frame var a: Pair
    load_pair(a, u)
    return sum_pair_low(a)
}

spec fn pair_iter(u: [16]u8, w0: nat, w1: nat, i: nat, slot: nat) -> nat
    decreases 4 - i
{
    if i >= 4 {
        if slot == 0 { w0 } else { w1 }
    } else {
        pair_iter(
            u,
            pair_mix(pair_raw(u, 0), pair_raw(u, 1), w0, w1, 0),
            pair_mix(pair_raw(u, 0), pair_raw(u, 1), w0, w1, 1),
            i + 1,
            slot,
        )
    }
}

fn from_words(out o: Pair, a: u64, b: u64)
    ensures o.w0 == a, o.w1 == b
    stack(32)
{
    o.w0 := a
    o.w1 := b
}

// Path 4: read-only pre-loop `frame var base: Pair` surviving a runtime `for` loop automatically
extern "C" fn chain_loop(u: [16]u8) -> u64
    ensures result == pair_iter(u, 0, 0, 0, 0)
    stack(192)
{
    frame var base: Pair
    frame var cur: Pair
    frame var nxt: Pair
    load_pair(base, u)
    frame var x0: u64 := 0
    frame var x1: u64 := 0
    for i in 0..4
        invariant pair_iter(u, 0, 0, 0, 0) == pair_iter(u, x0, x1, i, 0)
    {
        from_words(cur, x0, x1)
        mix_pair(nxt, base, cur)
        x0 := nxt.w0
        x1 := nxt.w1
    }
    return x0
}
// Path 5: 1-field `struct Status` with `ensures out.ok == status_fn(src, src.len)` (`frameArgOf` `len(y)` + zero wrapper!)
record Status { ok: vartime u64 }

spec fn status_ok(s: []u8, n: nat) -> nat {
    if n >= 4 && s[0] == 7 { 1 } else { 0 }
}

spec fn status_byte(s: []u8, n: nat, i: nat) -> u8 {
    if status_ok(s, n) == 1 { 7 } else { 0 }
}

spec fn status_out(s: []u8, n: nat) -> [8]u8 {
    [status_byte(s, n, i) for i in 0..8]
}

fn check_status(out st: Status, s: []vartime u8) -> vartime u64
    ensures st.ok == status_ok(s, s.len), result == status_ok(s, s.len)
    stack(32)
{
    if s.len >= 4 {
        if s[0] == 7 {
            st.ok := 1
            return 1
        }
    }
    st.ok := 0
    return 0
}

extern "C" fn chain_status_len(out dst: [8]u8, s: []vartime u8) -> vartime u64
    ensures dst == status_out(s, s.len), result == status_ok(s, s.len)
    stack(128)
{
    frame var st: Status
    let r = check_status(out st, s)
    if st.ok == 1 {
        for i in 0..8
            invariant dst[0..i] == status_out(s, s.len)[0..i]
        {
            dst[i] := 7
        }
        return r
    }
    for i in 0..8
        invariant dst[0..i] == status_out(s, s.len)[0..i]
    {
        dst[i] := 0
    }
    return r
}
// Path 6: an element that stands for all (`t each`) — loop with concrete per-field invariants ending in helper call (`norm(out, ...)`)
record Pair2 { lo: u64, hi: u64 }

spec fn pair_step(a: nat, b: nat, i: nat, n: nat, w: nat) -> nat
    decreases n - i
{
    if i >= n {
        if w == 0 { a } else { b }
    } else {
        pair_step(a + 1, b + 2, i + 1, n, w)
    }
}

spec fn pair_total(a: nat, b: nat, n: nat, w: nat) -> nat {
    pair_step(a, b, 0, n, w)
}

spec fn pair_word(a: nat, b: nat, w: nat) -> nat {
    if w == 0 { a } else { b }
}

fn write_pair(out dst: Pair2, a: u64, b: u64)
    ensures dst.lo == pair_word(a, b, 0), dst.hi == pair_word(a, b, 1)
    stack(32)
{
    dst.lo := a
    dst.hi := b
}

extern "C" fn range_equiv_per_field_loop(out dst: Pair2, a: u64, b: u64, n: vartime u64)
    requires a <= 1000, b <= 1000, n <= 16
    ensures dst.lo == pair_total(a, b, n, 0), dst.hi == pair_total(a, b, n, 1)
    stack(128)
{
    var x: u64 := a
    var y: u64 := b
    for i in 0..n
        invariant x <= 1000 + i, y <= 1000 + 2 * i,
                  pair_total(a, b, n, 0) == pair_step(x, y, i, n, 0),
                  pair_total(a, b, n, 1) == pair_step(x, y, i, n, 1)
    {
        x := x + 1
        y := y + 2
    }
    write_pair(dst, x, y)
}

// Path 7: an element that stands for all (`t each`) — heterogeneous per-field `ensures` (`__ode2_elem_*`) filled by helper call
spec fn hetero_lo(x: nat) -> nat { x + 3 }
spec fn hetero_hi(x: nat) -> nat { x + 7 }

extern "C" fn range_equiv_hetero_struct(out dst: Pair2, x: u64)
    requires x <= 1000
    ensures dst.lo == hetero_lo(x), dst.hi == hetero_hi(x)
    stack(128)
{
    let a = x + 3
    let b = x + 7
    write_pair(dst, a, b)
}
// Path 8: 2-hop user-defined forwarding `spec fn` aliases pre-collapsed by `fwd_wraps`
spec fn real_a(s: []u8, n: nat) -> nat { if n >= 8 && s[0] == 9 { 1 } else { 0 } }
spec fn real_b(s: []u8, n: nat) -> nat { if n >= 8 && s[1] == 8 { 1 } else { 0 } }
spec fn real_c(s: []u8, n: nat) -> nat { if n >= 8 && s[2] == 7 { 1 } else { 0 } }
spec fn real_d(s: []u8, n: nat) -> nat { if n >= 8 && s[3] == 6 { 1 } else { 0 } }

spec fn alias_a(s: []u8) -> nat { real_a(s, s.len) }
spec fn alias_b(s: []u8) -> nat { real_b(s, s.len) }
spec fn alias_c(s: []u8) -> nat { real_c(s, s.len) }
spec fn alias_d(s: []u8) -> nat { real_d(s, s.len) }

spec fn deep_check(s: []u8, n: nat) -> nat {
    if real_a(s, n) == 1 && real_b(s, n) == 1 && real_c(s, n) == 1 && real_d(s, n) == 1 { 11 } else { 22 }
}

spec fn outer_check(s: []u8, n: nat) -> nat {
    deep_check(s, n)
}

fn find_a(s: []vartime u8) -> vartime u64 in 0..2
    ensures result == alias_a(s)
    stack(32)
{
    if s.len >= 8 { if s[0] == 9 { return 1 } }
    return 0
}

fn find_b(s: []vartime u8) -> vartime u64 in 0..2
    ensures result == alias_b(s)
    stack(32)
{
    if s.len >= 8 { if s[1] == 8 { return 1 } }
    return 0
}

fn find_c(s: []vartime u8) -> vartime u64 in 0..2
    ensures result == alias_c(s)
    stack(32)
{
    if s.len >= 8 { if s[2] == 7 { return 1 } }
    return 0
}

fn find_d(s: []vartime u8) -> vartime u64 in 0..2
    ensures result == alias_d(s)
    stack(32)
{
    if s.len >= 8 { if s[3] == 6 { return 1 } }
    return 0
}

extern "C" fn fwd_alias_wrapper(s: []vartime u8) -> vartime u64
    ensures result == outer_check(s, s.len)
    stack(128)
{
    let a = find_a(s)
    let b = find_b(s)
    let c = find_c(s)
    let d = find_d(s)
    if a == 1 {
        if b == 1 {
            if c == 1 {
                if d == 1 { return 11 }
            }
        }
    }
    return 22
}
// Path 9: an array in the frame filled before the paths part (whose args include post-entry local `start` after an early return)
// surviving across a downstream `join invariant` diamond (Lean `Core.lean:exploreNexts` + Rust `verify.rs`).
spec fn pick_off(s: []u8, n: nat) -> nat {
    if n >= 8 && s[0] == 1 { 2 } else { 0 }
}

spec fn buf_elem(s: []u8, n: nat, off: nat, i: nat) -> nat {
    if off + i < n { s[off + i] } else { 0 }
}

spec fn buf_seq(s: []u8, n: nat, off: nat) -> [8]u8 {
    [buf_elem(s, n, off, i) for i in 0..8]
}

spec fn join_base(s: []u8) -> nat {
    if s[1] == 5 { 10 } else { 20 }
}

spec fn join_buf_ans(s: []u8, n: nat) -> nat {
    if n < 8 { 0 }
    else {
        join_base(s) + buf_elem(s, n, pick_off(s, n), 0)
    }
}

fn get_off(s: []vartime u8) -> vartime u64 in 0..4
    ensures result == pick_off(s, s.len)
    stack(32)
{
    if s.len >= 8 {
        if s[0] == 1 { return 2 }
    }
    return 0
}

fn fill_buf4(out dst: [8]vartime u8, s: []vartime u8, off: vartime u64)
    requires off <= 4
    ensures dst == buf_seq(s, s.len, off)
    stack(64)
{
    for i in 0..8
        invariant dst[0..i] == buf_seq(s, s.len, off)[0..i]
    {
        var b: vartime u8 := 0
        if off + i < s.len { b := s[off + i] }
        dst[i] := b
    }
}

extern "C" fn trunk_frame_run_across_join(s: []vartime u8) -> vartime u64
    requires s.len <= 256
    ensures result == join_buf_ans(s, s.len)
    stack(256)
{
    if s.len < 8 { return 0 }
    let off = get_off(s)
    var buf: [8]vartime u8
    fill_buf4(out buf, s, off)
    var base: vartime u64 := 20
    if s[1] == 5 { base := 10 }
    join invariant base <= 20, base == join_base(s)
    let v: vartime u64 = buf[0]
    return base + v
}
"""
        for entry in ("chain_via_local", "chain_direct_out", "chain_scalar", "chain_loop", "chain_status_len", "range_equiv_per_field_loop", "range_equiv_hetero_struct", "fwd_alias_wrapper", "trunk_frame_run_across_join"):
            with self.subTest(entry=entry), patch.dict(os.environ, ODE_PROOF_CACHE='0'):
                _pack_both(src, entry, require_each=entry in ('range_equiv_per_field_loop', 'range_equiv_hetero_struct'))

    def test_16_pilot_c318_postmortem_fixes(self):
        """Causal regression tests for pilot C318 lowering fixes (`x.u64(off)` in `spec fn`,
        `ensures out == le_bytes(eb, [e0, e1, ...])` list literal lifting, and bare struct capability
        argument address-taking without `out`), verified across x86-64 and arm64 in both verifiers."""
        src = """
record Hdr { a: u32, b: u32 }

spec fn rd_sum(x: [16]u8) -> nat {
    (x.u64(0) % 65536) + (x.u32(8) % 65536) + x.u16(12)
}

fn fill_hdr(out h: Hdr, x: [16]u8)
    ensures h.a == x.u64(0) % 65536, h.b == (x.u32(8) % 65536) + x.u16(12)
    stack(32)
{
    h.a := u32(x.u64(0) & 65535)
    let w: u64 = u64(x.u32(8)) & 65535
    let lo16: u64 = x[12]
    let hi16: u64 = x[13]
    let s: u64 = lo16 + hi16 * 256
    h.b := u32(w + s)
}

fn fill_le_list(out dst: [16]u8, a: u64, b: u64)
    ensures dst == le_bytes(8, [a, b])
    stack(32)
{
    dst.u64(0) := a
    dst.u64(8) := b
}

extern "C" fn c318_entry(out dst: [16]u8, x: [16]u8) -> u64
    ensures dst == le_bytes(8, [x.u64(0) % 65536, (x.u32(8) % 65536) + x.u16(12)]),
            result == rd_sum(x)
    stack(128)
{
    frame var hd: Hdr
    fill_hdr(hd, x)
    let a: u64 = u64(hd.a)
    let b: u64 = u64(hd.b)
    fill_le_list(dst, a, b)
    return a + b
}
"""
        _pack_both(src, "c318_entry")

    def test_17_c322_scratch_and_early_diags(self):
        from ode2_lower import Ode2LowerErr, lower_ode2_source
        # 1. Commutative `+` with stack-slot `frame(x86_64)` struct leaf on LHS and shift-mul BinOp on RHS
        #    (`v.a := h.a + (h.e >> 51) * 19`) with all callee-saved GPRs live on x86-64 fits inside
        #    the fixed 3-register scratch pool (`r10, r11, rax`) with zero spills.
        src_ok = """
const M: u64 = 2251799813685247
record Five { a: u64, b: u64, c: u64, d: u64, e: u64 }

spec fn carry_top(a: nat, b: nat, c: nat, d: nat, e: nat, f: nat) -> nat {
    (a % 2251799813685248) + (e / 2251799813685248) * 19 + b + c + d + f
}

extern "C" fn frame_carry(
    a: u64 in 0..9007199254740992,
    b: u64 in 0..100,
    c: u64 in 0..100,
    d: u64 in 0..100,
    e: u64 in 0..9007199254740992,
    f: u64 in 0..100,
) -> u64
    ensures result == carry_top(a, b, c, d, e, f)
    stack(128)
{
    frame(x86_64) var h: Five
    h.a := a & M
    h.b := b
    h.c := c
    h.d := d
    h.e := e
    frame(x86_64) var v: Five
    v.a := h.a + (h.e >> 51) * 19
    v.b := 0
    v.c := 0
    v.d := 0
    v.e := 0
    return v.a + b + c + d + f
}
"""
        _pack_both(src_ok, "frame_carry")

        # 2. Callable `fn` with >1 `out` parameter is diagnosed at compile time with actionable guidance.
        src_two_out = """
record Fe { w0: u64, w1: u64 }
fn bad_pair(out a: Fe, out b: Fe, v: u64)
    ensures a.w0 == v, a.w1 == v, b.w0 == v, b.w1 == v
    stack(32)
{
    a.w0 := v
    a.w1 := v
    b.w0 := v
    b.w1 := v
}
"""
        with self.assertRaises(Ode2LowerErr) as ctx1:
            lower_ode2_source(src_two_out, src="two_out.ode")
        self.assertIn("at most one `out`", str(ctx1.exception))
        self.assertIn("one `record`", str(ctx1.exception))

        # 3. Non-scalarized local struct (passed via `out`) supports constant-offset field invariants (`g.w0 == v`),
        #    while naming `g` whole in a `spec fn` call without `g == ...` is diagnosed at compile time.
        src_ok_inv = """
record Fe { w0: u64, w1: u64 }
spec fn fe_sum(x: Fe) -> nat { x.w0 + x.w1 }
fn init_fe(out o: Fe, v: u64)
    ensures o.w0 == v, o.w1 == v
    stack(32)
{
    o.w0 := v
    o.w1 := v
}
extern "C" fn ok_inv(v: u64 in 0..100) -> u64
    ensures result == v
    stack(128)
{
    frame var g: Fe
    init_fe(out g, v)
    var acc: u64 := 0
    for i in 0..4
        invariant g.w0 == v, acc == 0
    {
        acc := acc
    }
    return g.w0
}
"""
        _pack_both(src_ok_inv, "ok_inv")
        src_bad_inv = src_ok_inv.replace("invariant g.w0 == v, acc == 0", "invariant fe_sum(g) == v + v, acc == 0")
        with self.assertRaises(Ode2LowerErr) as ctx2:
            lower_ode2_source(src_bad_inv, src="bad_inv.ode")
        self.assertIn("is named by its elements at numbers", str(ctx2.exception))

    def test_constant_products_and_overlapping_bits(self):
        # The product may lose its high bits. Subtract the overlap once
        # for OR and twice for XOR. Exercise the instruction and the order.
        from elf_fixture import rebound
        for args, expr, answer in [
            ('x: u64 in 0..4294967296, d: u64 in 0..10', '(x *% 10) + d', 'x * 10 + d'),
            ('x: u64', 'x *% 2', '2 * (x % 9223372036854775808)'),
            ('x: u64, k: u64 in 3..4', 'k *% x', '(3 * x) % 18446744073709551616'),
            ('x: u64 in 0..256', 'x | 32', 'x + 32 - 32 * ((x / 32) % 2)'),
            ('x: u64 in 0..256', '32 | x', 'x + 32 - 32 * ((x / 32) % 2)'),
            ('x: u64', 'x | 9223372036854775809', 'x + 9223372036854775809 - (x & 9223372036854775809)'),
            ('x: u64 in 0..256', 'x ^ 48', 'x + 48 - 32 * ((x / 16) % 4)'),
            ('x: u64 in 0..256', '48 ^ x', 'x + 48 - 2 * (x & 48)'),
            ('x: u64 in 0..256', 'x + 48 - ((x & 48) << 1)', 'x ^ 48'),
            ('x: u64', 'x ^ 9223372036854775809', 'x + 9223372036854775809 - 2 * (x & 9223372036854775809)'),
        ]:
            for arch in ARCHES:
                with self.subTest(arch=arch,expr=expr),tempfile.TemporaryDirectory() as td:
                    path, obj = Path(td)/'scale.ode', Path(td)/'scale.o'
                    source = f'''extern "C" fn scale({args}) -> u64
    ensures result == {answer}
    stack(0)
{{ return {expr} }}
'''
                    path.write_text(source)
                    r = ode_audit.pack_verified(str(path),str(obj),fn_name='scale',target=arch,verifier='both')
                    self.assertEqual(r['verdict'],'shown')
                    claim = source.replace('== '+answer,'== x')
                    wrong = ode_canon.canonicalize_ode(claim,'scale',target=arch)
                    obj.write_bytes(rebound(obj.read_bytes(),r['symbol'],wrong))
                    check = ode_audit.audit_binary(str(obj),contract=wrong['contract_id'],verifier='both')
                    for name in ('lean','rust'):
                        self.assertTrue(r['verifiers'][name]['ok'])
                        self.assertFalse(check['verifiers'][name]['ok'])

    def test_letter_case_by_setting_a_bit(self):
        source = '''spec fn digit(c: nat) -> nat {
    if c >= 48 && c <= 57 { c - 48 }
    else if c >= 65 && c <= 70 { c - 55 }
    else if c >= 97 && c <= 102 { c - 87 }
    else { 16 }
}
extern "C" fn nibble(c: vartime u64 in 0..256) -> vartime u64 in 0..17
    ensures result == digit(c)
    stack(0)
{
    let d = c -% 48
    if d < 10 { return d }
    let a = (c | 32) -% 97
    if a < 6 { return a + 10 }
    return 16
}
'''
        # Toggling bits 4 and 5 maps exactly the ASCII digits to 0..9.
        # Toggling bits 5 and 6 of a folded letter maps a..f to 1..6.
        toggled = source.replace('c -% 48', 'c ^ 48')
        both = toggled.replace('(c | 32) -% 97', '(c | 32) ^ 96').replace(
            'a < 6 { return a + 10 }', 'a >= 1 && a <= 6 { return a + 9 }')
        for program in (source, toggled, both):
            with self.subTest(uses_xor=program != source, letters=program == both):
                for r in _pack_both(program, 'nibble').values():
                    self.assertTrue(r['verifiers']['rust']['ok'])

    def test_masked_union_excludes_a_byte_at_each_loop_step(self):
        # A set bit in each position of the mask excludes LF from the
        # whole word. A clear bit only says to examine the bytes in order.
        from elf_fixture import rebound
        src = '''spec fn line(s: []u8, i: nat) -> nat
    decreases s.len - i
{
    if i >= s.len { i }
    else if s[i] == 10 { i }
    else { line(s, i+1) }
}
extern "C" fn scan(s: []vartime u8) -> vartime u64 in 0..65536
    requires s.len <= 65535
    ensures result == line(s,0)
    stack(256)
{
    var p: u64 := 0
    while p + 8 <= s.len
        invariant p <= s.len, line(s,0) == line(s,p)
        decreases s.len - p
    {
        let w = s.u64(p)
        let m: u64 = 0x2020202020202020
        if ((w | (w >> 1)) & m) != m {
            unroll i in 0..8 {
                if s[p+i] == 10 { return p+i }
            }
        }
        p := p+8
    }
    for i in p..s.len
        invariant line(s,0) == line(s,i)
    {
        if s[i] == 10 { return i }
    }
    return s.len
}
'''
        # Use adjacent bits in either direction. The left shift discards
        # the top bit. The other seven bytes must not hide that fact.
        left = src.replace('>> 1', '<< 1').replace('0x2020202020202020', '0x4040404040404040')
        for arch, program in itertools.product(ARCHES, (src, left)):
            with self.subTest(arch=arch, left=program == left), tempfile.TemporaryDirectory() as td:
                path, obj = Path(td)/'scan.ode', Path(td)/'scan.o'
                path.write_text(program)
                history = {}
                r = ode_audit.pack_verified(str(path), str(obj), fn_name='scan', target=arch,
                                            verifier='both', search=history)
                self.assertEqual(r['verdict'], 'shown')
                # Reopening the oldest suffix before following each new
                # one used up the quick pass on both architectures.
                self.assertIsNone(history[r['symbol']]['attempts'][0]['limit'])
                # Eight 64s satisfy every marker. The word cannot be
                # skipped when looking for 64.
                bad = ode_canon.canonicalize_ode(program.replace('== 10', '== 64', 1), 'scan', target=arch)
                obj.write_bytes(rebound(obj.read_bytes(), r['symbol'], bad))
                audit = ode_audit.audit_binary(str(obj), contract=bad['contract_id'], verifier='both')
                for name in ('lean', 'rust'):
                    self.assertTrue(r['verifiers'][name]['ok'])
                    self.assertFalse(audit['verifiers'][name]['ok'])

    def test_masked_union_of_separate_inputs(self):
        src = '''extern "C" fn flag(x: vartime u64 in 0..256, y: vartime u64 in 0..256) -> vartime u64 in 0..2
    ensures result == 1
    stack(0)
{
    if ((x | y) & 8) == 8 {
        if x + y < 8 { return 0 }
    }
    return 1
}
'''
        for arch in ARCHES:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                path = Path(td)/'flag.ode'
                path.write_text(src)
                r = ode_audit.pack_verified(str(path), str(path.with_suffix('.o')), fn_name='flag',
                                            target=arch, verifier='both')
                self.assertEqual(r['verdict'], 'shown')
                self.assertTrue(r['verifiers']['rust']['ok'])

    def test_zero_union_implies_each_difference_is_zero(self):
        src = '''extern "C" fn matches(x: vartime u64 in 0..4294967296, y: vartime u64 in 0..4294967296, z: vartime u64 in 0..4294967296) -> vartime u64 in 0..2
    ensures result == 1
    stack(0)
{
    if (x | y) > x + y { return 0 }
    if ((x ^ y) | (z ^ x)) == 0 {
        if y != x { return 0 }
        if x != z { return 0 }
    }
    return 1
}
'''
        for arch in ARCHES:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                path = Path(td)/'matches.ode'
                path.write_text(src)
                result = ode_audit.pack_verified(str(path), str(path.with_suffix('.o')), fn_name='matches',
                                                 target=arch, verifier='both')
                self.assertEqual(result['verdict'], 'shown')
                self.assertTrue(result['verifiers']['rust']['ok'])

    def test_scalar_mask_fields(self):
        # A byte in every other position, two separated bit fields in one
        # byte, and the highest and lowest bits of a full machine word.
        cases = [
            ('s: [8]u8', 's.u64(0)', 0x00ff00ff00ff00ff,
             's[0] + 65536*s[2] + 4294967296*s[4] + 281474976710656*s[6]'),
            ('x: u64 in 0..256', 'x', 0xdf, 'x%32 + 64*(x/64)'),
            ('x: u64', 'x', 0x8000000000000001, 'x%2 + 9223372036854775808*(x/9223372036854775808)'),
            ('s: [8]u8', 's.u64(0)', 0x8080808080808080,
             ' + '.join(f'{128 << (8*i)}*(s[{i}]/128)' for i in range(8))),
            ('x: u64', 'x', 0x5555555555555555,
             ' + '.join(f'{1 << k}*((x/{1 << k})%2)' for k in range(0,64,2))),
        ]
        from elf_fixture import rebound
        for args,expr,mask,formula in cases:
            for arch in ARCHES:
                with self.subTest(arch=arch,mask=hex(mask)),tempfile.TemporaryDirectory() as root:
                    path, obj = (os.path.join(root,s) for s in ('field.ode','field.o'))
                    with open(path,'w') as f:
                        f.write(f'extern "C" fn field({args}) -> u64\n    ensures result == {formula}\n'
                                f'    stack(0)\n{{ return {expr} & {mask} }}\n')
                    result=ode_audit.pack_verified(path,obj,fn_name='field',target=arch,verifier='both')
                    self.assertEqual(result['verdict'],'shown')
                    # A different equation with matching name, claim and proof
                    # header must still fail in each proof reader.
                    bad=ode_canon.canonicalize(f'contract ({args}) -> u64 {{\n    ensures result == 0\n    stack(0)\n}}\n')
                    with open(obj,'rb') as f:
                        wrong=rebound(f.read(),result['symbol'],bad)
                    with open(obj,'wb') as f:
                        f.write(wrong)
                    answer=ode_audit.audit_binary(obj,contract=bad['contract_id'],verifier='both')
                    self.assertNotEqual(answer['verdict'],'shown')
                    for name in ('lean','rust'):
                        self.assertFalse(answer['verifiers'][name]['ok'])

    def test_quick_call_match_uses_fixed_quotients(self):
        # At a loop header the initial decimal accumulator can be written
        # either with the digits or with their source bytes minus 48.
        # Each accepted digit forces its wrapping quotient to be one.
        import prove, klin, kprove, varith
        rows = []
        diff = klin.Lin.of(0)
        for j in range(9):
            c, q, d = (klin.sym(f'v{3*j+i:05d}') for i in range(3))
            eq = c - 48 + (1-q).scale(1 << 64) - d
            rows[:0] = [9-d, 1-q, q, eq, -eq, d, (1 << 64)-1-d, c, 255-c]
            diff = diff.scale(10) + c - 48 - d
        for side in (diff,-diff):
            given = rows + [prove.negation(side)]
            proof = prove.refutation(given, quick=True)
            self.assertIsNotNone(proof)
            self.assertTrue(varith.refutes({varith.key(kprove.row(f)) for f in given}, proof))
        # The most recent digit is 9 for the byte 57. A claim that
        # changes its weight cannot be deduced.
        self.assertIsNone(prove.refutation(rows+[prove.negation(diff-d)], quick=True))

    def test_bound_propagation_uses_the_divided_row(self):
        import prove, klin, kprove, varith
        # Cancel x. The remaining coefficients have gcd 4, so the new
        # multiplier of y is 1, not 4. Both z and w must be at least 1.
        x,y,z,w = [klin.sym(t) for t in 'xyzw']
        rows = [-x, -y, x+y.scale(4)+z.scale(8)-1, x+y.scale(4)+w.scale(8)-1, 1-z-w]
        # Two probes of the last row leave only bound propagation, not a
        # second proof by general elimination.
        proof = prove.derive_divmod(rows,limit=2)
        self.assertIsNotNone(proof)
        self.assertTrue(varith.refutes({varith.key(kprove.row(r)) for r in rows},proof))
        self.assertIsNone(prove.derive_divmod(rows[:-1]+[2-z-w]))

    def test_a_constant_goal_can_refute_the_path(self):
        import prove, klin, kprove, varith
        # From x=113 and x=16*q+r=32*t+u the masked value r+32*t
        # is 97. Its strict upper branch is impossible. The negated
        # conclusion 0 >= 0 shares no variable with those facts.
        x,q,r,t,u = [klin.sym(f'v{i:05d}') for i in range(5)]
        equations = (x-113, x-q.scale(16)-r, x-t.scale(32)-u)
        facts = [row for eq in equations for row in (eq, -eq)] + [q,15-q,r,15-r,t,7-t,u,31-u]
        bad = r + t.scale(32) - 98
        goal = klin.Lin([], 0)
        rows = facts + [bad, goal]
        self.assertEqual(prove.bearing(rows,-1), [goal])
        self.assertIsNone(prove.derive_divmod([]))
        proof = prove.refutation(rows)
        self.assertIsNotNone(proof)
        self.assertTrue(varith.refutes({varith.key(kprove.row(f)) for f in rows},proof))
        self.assertIsNone(prove.refutation(facts + [bad+1, goal]))

    def test_packed_equality_retains_each_position(self):
        # A single machine comparison has to imply all four independent
        # equalities. With base 256 there could be a carry between pairs.
        import prove, klin, kprove, varith
        xs = [klin.sym(f'v{i:05d}') for i in range(8)]
        pairs = [xs[i] + xs[i+1] - 256 for i in range(0,8,2)]
        bounds = [b for x in xs for b in (x,255-x)]
        for base in (65536,256):
            combined = sum(p.scale(base**i) for i,p in enumerate(pairs))
            facts = bounds + [combined,-combined]
            for i,pair in enumerate(pairs):
                for bad in (pair-1,-pair-1):
                    system = facts + [bad]
                    proof = prove.refutation(system)
                    if base==65536:
                        self.assertIsNotNone(proof,(i,bad))
                        self.assertTrue(varith.refutes({varith.key(kprove.row(r)) for r in system}, proof))
                    elif i==1 and bad==pair-1:
                        # Lowering pair zero from 256 to 0 permits 257 in pair one.
                        self.assertIsNone(proof)
        src='''extern "C" fn pairs(s: [8]vartime u8) -> vartime u64 in 0..2
    ensures result == if s[0]+s[1] == 256 && s[2]+s[3] == 256 &&
                         s[4]+s[5] == 256 && s[6]+s[7] == 256 { 1 } else { 0 }
    stack(0)
{
    let w = s.u64(0)
    let mask: u64 = 0x00ff00ff00ff00ff
    if (w & mask) + ((w >> 8) & mask) != 0x0100010001000100 { return 0 }
    return 1
}
'''
        for result in _pack_both(src,'pairs').values():
            self.assertTrue(result['verifiers']['rust']['ok'])

    def test_18_tighten_row_bitmask_branch(self):
        # Integer GCD tightening (`tightenRow` / `primNeqRow`) turns `8 * bit >= 1` and
        # `-8 * bit >= 0` from `if (x & 8) != 0` directly into `bit >= 1` and `-bit >= 0`,
        # matching `(x / 8) % 2` with ZERO `t carry` overhead in both Lean and Rust.
        src = """
spec fn check_flags(x: nat) -> nat {
    if (x / 8) % 2 != 0 { 0 }
    else if (x / 4) % 2 == 0 { 1 }
    else if x / 16 >= 2 { 2 }
    else { 3 }
}

extern "C" fn bitmask_branch(x: vartime u64 in 0..256) -> vartime u64 in 0..4
    ensures result == check_flags(x)
    stack(0)
{
    if (x & 8) != 0 { return 0 }
    if (x & 4) == 0 { return 1 }
    if (x & 240) >= 32 { return 2 }
    return 3
}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory() as td:
                ode_p = os.path.join(td, "bitmask.ode")
                obj_p = os.path.join(td, f"{arch}.o")
                with open(ode_p, "w") as f:
                    f.write(src)
                res = ode_audit.pack_verified(
                    ode_p, out_obj=obj_p,
                    fn_name="bitmask_branch", target=arch, verifier=VERIFIER,
                )
                self.assertEqual(res.get("verdict"), "shown", f"{arch}: {res}")
                vmap = res.get("verifiers") or {}
                self.assertTrue(vmap.get("lean", {}).get("ok"), f"accord-verify-lean failed: {vmap}")
                self.assertTrue(vmap.get("rust", {}).get("ok"), f"accord-verify-rust failed: {vmap}")
                prf_txt = delivered.proof_of(obj_p).decode()
                self.assertNotIn("t carry", prf_txt, f"{arch} proof should not need t carry:\n{prf_txt}")

    def test_19_prove_best_last_preserves_downstream_failure(self):
        # When `t neq 0` on a loop body succeeds and hits a real downstream `in_spec=False`
        # arithmetic failure (`r + inc <= 2^64 - 1`), backtracking into a shallower `need spec`
        # retry must NOT overwrite `best_last` with the shallower inner spec failure.
        src = """
spec fn item_val(s: []u8, n: nat, i: nat) -> u8 {
    if i < n { s[i] } else { 0 }
}

spec fn cnt_eq(s: []u8, n: nat, w: nat, i: nat, acc: nat) -> nat
    decreases 8 - i
{
    if i >= 8 { acc }
    else { cnt_eq(s, n, w, i + 1, acc + (if item_val(s, n, i) == w { 1 } else { 0 })) }
}

spec fn dbl(x: nat) -> nat { x * 2 }

spec fn acc_loop(s: []u8, n: nat, w: nat) -> nat
    decreases w
{
    if w <= 1 { 0 } else { acc_loop(s, n, w - 1) + dbl(cnt_eq(s, n, w - 1, 0, 0)) }
}

spec fn out_byte(s: []u8, n: nat, col: nat, w: nat) -> u8 {
    if w == 0 || w >= 3 { 0 }
    else if col == 0 { acc_loop(s, n, w) % 256 }
    else { 0 }
}

fn fill_items(out buf: [8]u8, s: []vartime u8, n: vartime u64)
    requires s.len <= 8, n <= s.len
    ensures buf == [item_val(s, n, i) for i in 0..8]
    stack(32)
{
    for i in 0..8
        invariant buf[0..i] == [item_val(s, n, j) for j in 0..i]
    {
        if i < n { buf[i] := s[i] } else { buf[i] := 0 }
    }
}

fn unbounded_dbl(x: vartime u64) -> vartime u64
    requires x <= 8
    ensures result >= x
    stack(32)
{
    return x * 2
}

extern "C" fn count_and_add(out a: [4]u8, s: []vartime u8, n: vartime u64, col: vartime u64)
    requires s.len <= 8, n <= s.len
    ensures a == [out_byte(s, n, col, j) for j in 0..4]
    stack(256)
{
    var buf: [8]vartime u8
    fill_items(out buf, s, n)
    a[0] := 0
    var r: vartime u64 := 0
    for w in 1..3
        invariant r <= w * 100, r == acc_loop(s, n, w),
                  a[0..w] == [out_byte(s, n, col, j) for j in 0..w]
    {
        if col == 0 { a[w] := u8(r) } else { a[w] := 0 }
        var c: vartime u64 := 0
        for i in 0..8
            invariant c <= i, cnt_eq(s, n, w, 0, 0) == cnt_eq(s, n, w, i, c)
        {
            if buf[i] == w { c := c + 1 }
        }
        let inc = unbounded_dbl(c)
        r := r + inc
    }
    a[3] := 0
}
"""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "diag.ode")
            with open(ode_p, "w") as f:
                f.write(src)
            with self.assertRaises(ode_audit.PackProofError) as ctx:
                ode_audit.pack_verified(
                    ode_p, out_obj=os.path.join(td, "d.o"),
                    fn_name="count_and_add", target="arm64", verifier="lean",
                )
            err = str(ctx.exception)
            self.assertIn("need entail", err, f"expected downstream need entail, got:\n{err[:400]}")
            self.assertIn("gs 18446744073709551615 ", err, f"expected downstream 2^64-1 overflow diag, got:\n{err[:400]}")

    def test_19b_either_words_probe_does_not_abort_full_search(self):
        # At `need either`, `prove.py` probes `t words` before falling back to `t value`.
        # When `t words` is refused and `t value` hits the quick-pass churn cap, the discarded
        # `t words` refusal must not overwrite `best_last` and suppress the full search pass.
        src = """
spec fn zero(x: nat) -> nat { 0 }
spec fn w_at(x: nat, i: nat) -> nat { (x + i) % 256 }
spec fn step_w(x: nat, n: nat, i: nat) -> nat
    decreases n
{
    if n == 0 { w_at(x, i) } else { step_w(x, n - 1, i) }
}
spec fn wrap_w(x: nat, n: nat, i: nat) -> nat {
    if n > 0 { step_w(x, n, i) + zero(i) } else { w_at(x, i) }
}
spec fn out_w(x: nat, n: nat, i: nat) -> nat { wrap_w(x, n, i) + zero(x) }
spec fn out_bytes(x: nat, n: nat) -> [32]u8 {
    le_bytes(4, [out_w(x, n, i) for i in 0..8])
}
spec fn p32_w(a: nat, b: nat, c: nat, d: nat, i: nat) -> nat {
    if i < 4 {
        if i < 2 {
            if i == 0 { a % 4294967296 } else { a / 4294967296 }
        } else {
            if i == 2 { b % 4294967296 } else { b / 4294967296 }
        }
    } else {
        if i < 6 {
            if i == 4 { c % 4294967296 } else { c / 4294967296 }
        } else {
            if i == 6 { d % 4294967296 } else { d / 4294967296 }
        }
    }
}
fn pack4(out dst: [32]vartime u8, a: vartime u64, b: vartime u64, c: vartime u64, d: vartime u64)
    ensures dst == le_bytes(4, [p32_w(a, b, c, d, i) for i in 0..8])
    stack(0)
{
    dst.u64(0) := a; dst.u64(8) := b; dst.u64(16) := c; dst.u64(24) := d
}
extern "C" fn f_ok(out dst: [32]vartime u8, x: vartime u64 in 0..1000, n: vartime u64 in 1..4)
    ensures dst == out_bytes(x, n)
    stack(128)
{
    var v0: vartime u64 := x & 255
    var v1: vartime u64 := (x + 1) & 255
    var v2: vartime u64 := (x + 2) & 255
    var v3: vartime u64 := (x + 3) & 255
    var v4: vartime u64 := (x + 4) & 255
    var v5: vartime u64 := (x + 5) & 255
    var v6: vartime u64 := (x + 6) & 255
    var v7: vartime u64 := (x + 7) & 255
    for k in 0..n
        invariant v0 < 4294967296, v0 == step_w(x, k, 0),
                  v1 < 4294967296, v1 == step_w(x, k, 1),
                  v2 < 4294967296, v2 == step_w(x, k, 2),
                  v3 < 4294967296, v3 == step_w(x, k, 3),
                  v4 < 4294967296, v4 == step_w(x, k, 4),
                  v5 < 4294967296, v5 == step_w(x, k, 5),
                  v6 < 4294967296, v6 == step_w(x, k, 6),
                  v7 < 4294967296, v7 == step_w(x, k, 7)
    {
        v0 := v0
    }
    pack4(dst, v0 + (v1 << 32), v2 + (v3 << 32), v4 + (v5 << 32), v6 + (v7 << 32))
}
"""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "either_probe.ode")
            with open(ode_p, "w") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    ode_p, out_obj=os.path.join(td, f"ep_{arch}.o"),
                    fn_name="f_ok", target=arch, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown")

    def test_19c_branch_neq_probe_does_not_abort_full_search(self):
        # At `need branch_neq`, `prove.py` probes `t neq 0` before splitting `t live`.
        # When `t neq 0` fails downstream (e.g. a word-table `ensures` needs `n < 16` or `n > 16`
        # in `facts`, not `.neq` in `spec`) and `t live` then hits the quick-pass churn cap,
        # the discarded `t neq 0` refusal must not stay in `best_last` and suppress Pass 2.
        src = """
spec fn leaf_words(b: []u8, pos: nat, n: nat) -> [8]u32 {
    [b[pos] + i for i in 0..8]
}
spec fn sub16_words(s: [16]u8) -> [8]u32 {
    [s[i] for i in 0..8]
}
spec fn merge_words(l: [8]u32, r: [8]u32) -> [8]u32 {
    [(l[i] + r[i]) % 4294967296 for i in 0..8]
}
spec fn tree_at(b: []u8, pos: nat, n: nat, lim: nat) -> [8]u32
    decreases lim
{
    if n <= 2 || lim == 0 { leaf_words(b, pos, n) }
    else if n == 32 { sub16_words(b[pos..pos + 16]) }
    else if n == 16 { sub16_words(b[pos..pos + 16]) }
    else if n == 8 { leaf_words(b, pos, n) }
    else if n == 4 { leaf_words(b, pos, n) }
    else {
        let half: nat = lim / 2
        let cut: nat = half + 1
        if n <= cut { tree_at(b, pos, n, half) }
        else { merge_words(tree_at(b, pos, cut, half), tree_at(b, pos + cut, n - cut, half)) }
    }
}
fn leaf_fn(out dst: [8]vartime u32, b: []vartime u8, pos: vartime u64, n: vartime u64)
    requires pos + n <= b.len, n >= 1
    ensures dst == leaf_words(b, pos, n)
    stack(0)
{
    let x: vartime u32 = u32(b[pos])
    for i in 0..8 invariant dst[0..i] == [u32(b[pos]) + u32(j) for j in 0..i] {
        dst[i] := x + u32(i)
    }
}
fn sub16(out dst: [8]vartime u32, s: [16]vartime u8)
    ensures dst == sub16_words(s)
    stack(0)
{
    for i in 0..8 invariant dst[0..i] == [u32(s[j]) for j in 0..i] {
        dst[i] := u32(s[i])
    }
}
fn merge_fn(mut r: [8]vartime u32, l: [8]vartime u32)
    ensures r == merge_words(l, old(r))
    stack(0)
{
    for i in 0..8
        invariant r[0..i] == [(l[j] + old(r)[j]) % 4294967296 for j in 0..i],
                  r[i..8] == old(r)[i..8]
    {
        let lv: vartime u32 = l[i]
        let rv: vartime u32 = r[i]
        r[i] := lv +% rv
    }
}
fn build_at(out dst: [8]vartime u32, b: []vartime u8, pos: vartime u64, n: vartime u64, lim: vartime u64)
    requires pos + n <= b.len, b.len < 1024, n >= 1, n <= lim + 1, lim <= 63
    ensures dst == tree_at(b, pos, n, lim)
    decreases lim
    stack(256 + 256 * bits(lim / 2))
{
    if n <= 2 { leaf_fn(dst, b, pos, n); return }
    if n == 32 { sub16(dst, b + pos); return }
    if n == 16 { sub16(dst, b + pos); return }
    if n == 8 { leaf_fn(dst, b, pos, n); return }
    if n == 4 { leaf_fn(dst, b, pos, n); return }
    let half = lim >> 1
    frame(x86_64) let cut = half + 1
    if n <= cut { build_at(dst, b, pos, n, half); return }
    var left: [8]vartime u32
    var right: [8]vartime u32
    build_at(out left, b, pos, cut, half)
    build_at(out right, b, pos + cut, n - cut, half)
    merge_fn(mut right, left)
    dst[0] := right[0]; dst[1] := right[1]; dst[2] := right[2]; dst[3] := right[3]
    dst[4] := right[4]; dst[5] := right[5]; dst[6] := right[6]; dst[7] := right[7]
}
extern "C" fn f_neq(out dst: [8]vartime u32, b: []vartime u8)
    requires b.len >= 3, b.len < 64
    ensures dst == tree_at(b, 0, b.len, 63)
    stack(2048)
{
    build_at(dst, b, 0, b.len, 63)
}
"""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "neq_probe.ode")
            with open(ode_p, "w") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    ode_p, out_obj=os.path.join(td, f"np_{arch}.o"),
                    fn_name="f_neq", target=arch, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown")

    def test_20_out_struct_refinement_bounds(self):
        # The range of a field: promised of an `out` record, and asked of one that is read (`rbelow`)
        # (`u64 in 0..B`, indexed `PairB[B]`, explicit `requires p.f < B` / `ensures o.f < B`)
        # across Lean (`Core.lean`/`Sound*.lean`) and Rust (`verify2-rs`), including:
        # 1. `out Struct` -> sub-call propagation -> what the caller knows of its array
        # 2. `out PairB[16]` -> `PairB[16]` call boundary (`callRegBoundsOk`)
        # 3. `PairB[16]` -> `PairB[16]` forwarding (`bytesConstPart`)
        # 4. manual `frame var` initialization -> `PairB[16]` (`callRegBoundsOk`)
        src_ok = """
record Hdr {
    ok: u64 in 0..2,
    chk: u64 in 0..2,
    sz: u64 in 0..9,
    val: u64,
}

record PairB[B: nat] {
    x: u64 in 0..B,
    y: u64 in 0..B,
}

spec fn h_ok(x: nat) -> nat { if x >= 10 { 1 } else { 0 } }
spec fn h_chk(x: nat) -> nat { if x >= 10 { (x / 4) % 2 } else { 0 } }
spec fn h_sz(x: nat) -> nat { if x >= 10 { x % 8 } else { 0 } }
spec fn h_val(x: nat) -> nat { if x >= 10 { x } else { 0 } }
spec fn combo(x: nat) -> nat { h_chk(x) * 4 + h_sz(x) + (x % 16) + 1 }

fn empty_hdr(out o: Hdr)
    ensures o.ok == 0, o.chk == 0, o.sz == 0, o.val == 0
    stack(32)
{
    o.ok := 0
    o.chk := 0
    o.sz := 0
    o.val := 0
}

fn parse_hdr(out o: Hdr, x: vartime u64 in 0..256)
    ensures o.ok == h_ok(x), o.chk == h_chk(x), o.sz == h_sz(x), o.val == h_val(x)
    stack(128)
{
    if x < 10 {
        empty_hdr(o)
        return
    }
    o.ok := 1
    o.chk := (x >> 2) & 1
    o.sz := x & 7
    o.val := x
}

fn fill_pair(out p: PairB[16], x: vartime u64 in 0..256)
    ensures p.x == x % 16, p.y == 1
    stack(32)
{
    p.x := x & 15
    p.y := 1
}

fn sum_pair_inner(p: PairB[16]) -> u64 in 0..32
    ensures result == p.x + p.y
    stack(32)
{
    return p.x + p.y
}

fn sum_pair(p: PairB[16]) -> u64 in 0..32
    ensures result == p.x + p.y
    stack(64)
{
    return sum_pair_inner(p)
}

fn use_bounds(chk: vartime u64 in 0..2, sz: vartime u64 in 0..9, ps: u64 in 0..32) -> u64 in 0..60
    ensures result == chk * 4 + sz + ps
    stack(32)
{
    return chk * 4 + sz + ps
}

extern "C" fn test_out_bounds(x: vartime u64 in 0..256) -> u64 in 0..60
    ensures result == combo(x)
    stack(256)
{
    frame var hd: Hdr
    frame var pr: PairB[16]
    parse_hdr(out hd, x)
    fill_pair(out pr, x)
    let ps = sum_pair(pr)
    return use_bounds(hd.chk, hd.sz, ps)
}
"""
        _pack_both(src_ok, "test_out_bounds")

        # Explicit `requires p.a < 10, p.b < 10` on plain `Struct` (forwarding via `bytesConstPart`)
        # plus `out Raw` (`ensures o.a < 10`) -> `Raw` (`requires p.a < 10`) chaining!
        src_manual = """
record Raw { a: u64, b: u64 }
fn init_raw(out o: Raw, x: vartime u64 in 0..8)
    ensures o.a == x, o.b == 3, o.a < 10, o.b < 10
    stack(32)
{
    o.a := x
    o.b := 3
}
fn read_raw(p: Raw) -> u64 in 0..20
    requires p.a < 10, p.b < 10
    ensures result == p.a + p.b
    stack(32)
{
    return p.a + p.b
}
extern "C" fn test_manual_rbelow(x: vartime u64 in 0..8) -> u64 in 0..20
    ensures result == x + 3
    stack(128)
{
    frame var r: Raw
    init_raw(out r, x)
    return read_raw(r)
}
"""
        _pack_both(src_manual, "test_manual_rbelow")

        # Negative 1: violating an `&out Struct` field refinement bound (`chk := 5` with `u64<0..2>`) must be refused.
        src_bad_out = """
record Tiny { chk: u64 in 0..2, v: u64 }
extern "C" fn bad_bound(out o: Tiny)
    ensures o.chk == 5, o.v == 0
    stack(32)
{
    o.chk := 5
    o.v := 0
}
"""
        # Negative 2: passing `&Raw` with weaker bound (`p.a < 20`) to a callee requiring `p.a < 10` must be refused.
        src_bad_in = """
record Raw { a: u64, b: u64 }
fn read_raw(p: Raw) -> u64 in 0..20
    requires p.a < 10, p.b < 10
    ensures result == p.a + p.b
    stack(32)
{
    return p.a + p.b
}
extern "C" fn bad_caller(r: Raw) -> u64 in 0..30
    requires r.a < 20, r.b < 10
    ensures result == r.a + r.b
    stack(128)
{
    return read_raw(r)
}
"""
        for bad_src, fnm in [(src_bad_out, "bad_bound"), (src_bad_in, "bad_caller")]:
            with tempfile.TemporaryDirectory() as td:
                p = os.path.join(td, "bad.ode")
                with open(p, "w") as f:
                    f.write(bad_src)
                with self.assertRaises(ode_audit.PackProofError):
                    ode_audit.pack_verified(
                        p, out_obj=os.path.join(td, "b.o"),
                        fn_name=fnm, target="x86_64", verifier=VERIFIER,
                    )

        # Typed array indexing (`p[1] < 16` on `[2]u64` -> byte offset +8, width 8, NOT byte +1 width 1)
        src_arr = """
extern "C" fn read_u64_idx1(p: [2]u64) -> u64 in 0..16
    requires p[1] < 16
    ensures result == p[1]
    stack(32)
{
    return p.u64(8)
}
"""
        _pack_both(src_arr, "read_u64_idx1")

        # Out-of-range offset and vacuous non-positive upper bound rejected at contract fit time (never silently skipped)
        for bad_clause, want_err in [
            ('extern "C" fn f(p: [16]u8) -> u64 requires p.u64(16) < 10 ensures result == 0 stack(0) { return 0 }', "no call is seen to meet its `requires`"),
            ('extern "C" fn f(p: [2]u64) -> u64 requires p[0] < 0 ensures result == 0 stack(0) { return 0 }', "no call is seen to meet its `requires`"),
        ]:
            with self.assertRaises(ValueError) as cm:
                ode_canon.canonicalize_ode(bad_clause, "f")
            self.assertIn(want_err, str(cm.exception))

        # `accord-verify-lean` refuses a promise about a place in no array that is written, or past its end (as verify2-rs does)
        import subprocess
        lean_bin = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "accord-verify-lean")
        for stmt_extra, want_msg in [
            ("left x otu 0 1", "no such place"),
            ("left x out 8 1", "no such place"),
        ]:
            with tempfile.TemporaryDirectory() as td:
                sp_p = os.path.join(td, "s.stmt")
                pf_p = os.path.join(td, "s.pf")
                with open(sp_p, "w") as f:
                    f.write(f"fn f\nmachine x86-64\narg out out 8\n{stmt_extra}\nstack 0\ni 0 1 .ret\n")
                with open(pf_p, "w") as f:
                    f.write("for f\n")
                r = subprocess.run([lean_bin, "--statement", sp_p, pf_p],
                                   capture_output=True, text=True)
                self.assertNotEqual(r.returncode, 0, r.stdout + r.stderr)
                self.assertIn(want_msg, r.stdout + r.stderr)

    def test_21_derive_divmod_carry_chain_to_a_promise(self):
        # Regression for `prove.py:derive_divmod` Step 1 (`iters < 32`) + Step 2 (`min` unit-coeff
        # substitution order): a 5-limb 51-bit carry propagation chain storing all 5 words into an
        # `out Five` with `w4: u64 in 0..=B` requires telescoping the 8-byte store of `r4` alongside
        # a 9-step carry chain without exploding quotient coefficients (`2^51^5`).
        src = """
const B: u64 = 2251799813685248
const M: u64 = 2251799813685247
const L: u64 = 6755399441055744

record Five {
    w0: u64 in 0..B,
    w1: u64 in 0..B,
    w2: u64 in 0..B,
    w3: u64 in 0..B,
    w4: u64 in 0..=B,
}

spec fn step51_w(s0: nat, s1: nat, s2: nat, s3: nat, s4: nat, k: nat) -> nat {
    let t1 = s1 + (s0 / B);
    let t2 = s2 + (t1 / B);
    let t3 = s3 + (t2 / B);
    let t4 = s4 + (t3 / B);
    let r0 = (s0 % B) + 19 * (t4 / B);
    let r1 = (t1 % B) + (r0 / B);
    let r2 = (t2 % B) + (r1 / B);
    let r3 = (t3 % B) + (r2 / B);
    let r4 = (t4 % B) + (r3 / B);
    if k == 0 { r0 % B }
    else if k == 1 { r1 % B }
    else if k == 2 { r2 % B }
    else if k == 3 { r3 % B }
    else { r4 }
}

extern "C" fn carry_step(out dst: Five, s0: u64, s1: u64, s2: u64, s3: u64, s4: u64)
    requires s0 < L, s1 < L, s2 < L, s3 < L, s4 < L
    ensures dst.w0 == step51_w(s0, s1, s2, s3, s4, 0),
            dst.w1 == step51_w(s0, s1, s2, s3, s4, 1),
            dst.w2 == step51_w(s0, s1, s2, s3, s4, 2),
            dst.w3 == step51_w(s0, s1, s2, s3, s4, 3),
            dst.w4 == step51_w(s0, s1, s2, s3, s4, 4)
    stack(128)
{
    let t1 = s1 + (s0 >> 51)
    let t2 = s2 + (t1 >> 51)
    let t3 = s3 + (t2 >> 51)
    let t4 = s4 + (t3 >> 51)
    let r0 = (s0 & M) + 19 * (t4 >> 51)
    let r1 = (t1 & M) + (r0 >> 51)
    let r2 = (t2 & M) + (r1 >> 51)
    let r3 = (t3 & M) + (r2 >> 51)
    let r4 = (t4 & M) + (r3 >> 51)
    dst.w0 := r0 & M
    dst.w1 := r1 & M
    dst.w2 := r2 & M
    dst.w3 := r3 & M
    dst.w4 := r4
}
"""
        _pack_both(src, "carry_step")

    def test_22_goal_elem_fwd_and_x86_call_diag_no_double_slot(self):
        # 1. `goal_elem_fwd` in `prove.py` collapses compiler-generated goal `__ode2_elem_*` / `f1`
        #    1-call wrappers so composed `le_bytes(8, [...])` struct helpers (`stage1(out mid);
        #    stage2(o, &mid)`) close in <= 42 queries. Skip forward probes for scalar bodies.
        # 2. `ode_tool.py` must not double-count the x86-64 8-byte `call` return-address slot
        #    on `hl_meta["local_stack"]` (which `hl_alloc.total_stack` already includes) when
        #    diagnosing a callee `requires` failure on an auto-stack caller.
        src = """
record Pair { w0: u64, w1: u64, }

spec fn mix_a(x: nat, y: nat) -> nat { (x % 1024) + (y % 1024) + ((x / 1024) % 512) }
spec fn mix_b(x: nat, y: nat) -> nat { ((x + y) % 2048) + ((y / 2048) % 256) }

spec fn s1_w(a0: nat, a1: nat, b0: nat, b1: nat, k: nat) -> nat {
    if k == 0 { mix_a(a0, b0) + mix_b(a1, b1) }
    else { mix_b(a0, b1) + mix_a(a1, b0) }
}

spec fn s2_w(x0: nat, x1: nat, y0: nat, y1: nat, k: nat) -> nat {
    if k == 0 { (x0 % 4096) + (y0 % 4096) + (x1 % 256) + (y1 % 256) }
    else { (x1 % 4096) + (y1 % 4096) + (x0 % 256) + (y0 % 256) }
}

spec fn comp_w(a0: nat, a1: nat, b0: nat, b1: nat, k: nat) -> nat {
    s2_w(b0, b1, s1_w(a0, a1, b0, b1, 0), s1_w(a0, a1, b0, b1, 1), k)
}

fn leaf_a(x: u64, y: u64) -> u64 in 0..4096
    ensures result == mix_a(x, y)
{
    frame(x86_64) var t0: u64 := x & 1023
    frame(x86_64) var t1: u64 := y & 1023
    return t0 + t1 + ((x >> 10) & 511)
}

fn leaf_b(x: u64, y: u64) -> u64 in 0..4096
    ensures result == mix_b(x, y)
{
    frame(x86_64) var t: u64 := (x & 2047) + (y & 2047)
    return (t & 2047) + ((y >> 11) & 255)
}

fn stage1(out o: Pair, a: Pair, b: Pair)
    ensures o == le_bytes(8, [s1_w(a.w0, a.w1, b.w0, b.w1, i) for i in 0..2])
{
    let p0 = leaf_a(a.w0, b.w0)
    let q0 = leaf_b(a.w1, b.w1)
    let p1 = leaf_b(a.w0, b.w1)
    let q1 = leaf_a(a.w1, b.w0)
    o.w0 := p0 + q0
    o.w1 := p1 + q1
}

fn stage2(out o: Pair, x: Pair, y: Pair)
    ensures o == le_bytes(8, [s2_w(x.w0, x.w1, y.w0, y.w1, i) for i in 0..2])
{
    o.w0 := (x.w0 & 4095) + (y.w0 & 4095) + (x.w1 & 255) + (y.w1 & 255)
    o.w1 := (x.w1 & 4095) + (y.w1 & 4095) + (x.w0 & 255) + (y.w0 & 255)
}

extern "C" fn compose_pairs(out o: Pair, a: Pair, b: Pair)
    ensures o == le_bytes(8, [comp_w(a.w0, a.w1, b.w0, b.w1, i) for i in 0..2])
    stack(128)
{
    frame var mid: Pair
    stage1(out mid, a, b)
    stage2(o, b, mid)
}
"""
        old_asks = os.environ.get("ODE_PROVE_MAX_ASKS")
        os.environ["ODE_PROVE_MAX_ASKS"] = "42"
        try:
            _pack_both(src, "compose_pairs", check_same_id=False)
        finally:
            if old_asks is None:
                os.environ.pop("ODE_PROVE_MAX_ASKS", None)
            else:
                os.environ["ODE_PROVE_MAX_ASKS"] = old_asks

        # Diagnostic regression: auto-stack x86_64 caller violating callee `requires` must NOT emit
        # false `call/bl stack budget exhausted` due to double-counting the 8-byte return-address slot.
        import subprocess
        src_bad_req = """
fn callee_req(x: u64) -> u64
    requires x < 10
    ensures result == x
{
    frame(x86_64) var t: u64 := x
    return t
}

extern "C" fn caller_bad_req(x: u64) -> u64
    requires x < 20
    ensures result == x
    stack(64)
{
    frame(x86_64) var s: u64 := 0
    let r = callee_req(x)
    return r + s
}
"""
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "bad_req.ode")
            with open(p, "w") as f:
                f.write(src_bad_req)
            r = subprocess.run(
                [sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"), "pack", p, "--fn", "caller_bad_req", "--target", "x86_64",
                 "--out", os.path.join(td, "b.o")],
                capture_output=True, text=True,
            )
            out_txt = r.stdout + r.stderr
            self.assertNotEqual(r.returncode, 0, out_txt)
            self.assertNotIn("stack budget exhausted", out_txt, out_txt)
            self.assertIn("callee `requires`", out_txt, out_txt)

    def test_23_assume_eq_neq_short_circuit_repeated_select(self):
        # Short-circuiting `assumeEq` / `assumeNeq` in `Core.lean` and `verify2-rs/src/verify.rs`
        # when `a == b` is already plain in `facts` or `a != b` is already recorded in `spec.neq`:
        # 8 consecutive `select(bit == 1, ...)` on an arbitrary `u64` split only once (2 paths,
        # 0 proof items on selects #2..#8) and verify in <= 80 queries on both ISAs and verifiers.
        src = """
record Fe { w0: u64, w1: u64, w2: u64, w3: u64, }
inline fn choose(out o: Fe, a: Fe, b: Fe, bit: u64) {
    o.w0 := select(bit == 1, b.w0, a.w0)
    o.w1 := select(bit == 1, b.w1, a.w1)
    o.w2 := select(bit == 1, b.w2, a.w2)
    o.w3 := select(bit == 1, b.w3, a.w3)
}
spec fn csel_w(a: nat, b: nat, bit: nat) -> nat { if bit == 1 { b } else { a } }
extern "C" fn swap8(out o: Fe, a: Fe, b: Fe, bit: u64)
    ensures o.w0 == csel_w(a.w0, b.w0, bit),
            o.w1 == csel_w(a.w1, b.w1, bit),
            o.w2 == csel_w(a.w2, b.w2, bit),
            o.w3 == csel_w(a.w3, b.w3, bit)
    stack(128)
{
    frame var t: Fe
    choose(out t, a, b, bit)
    choose(o, a, t, bit)
}
"""
        old_asks = os.environ.get("ODE_PROVE_MAX_ASKS")
        os.environ["ODE_PROVE_MAX_ASKS"] = "80"
        try:
            _pack_both(src, "swap8")
        finally:
            if old_asks is None:
                os.environ.pop("ODE_PROVE_MAX_ASKS", None)
            else:
                os.environ["ODE_PROVE_MAX_ASKS"] = old_asks

    def test_24_filled_spec_goal_for_scalar_held_alias(self):
        # `symEnsureFilled` (`hasSeqHeld` in `Core.lean` & `has_seq_held` in `verify2-rs/src/expr.rs`)
        # must enter `specGoal` whenever `s.spec` holds ANY `.value` (including scalar helper calls),
        # not only `.seq`-carrying calls: storing 4 scalar helper results whose contract names a local
        # alias for a recursive `spec fn` matches the target `spec fn` without unrolling the recursion.
        src = """
record Pair { w0: u64, w1: u64, }

spec fn rec_mix(x: nat, n: nat) -> nat
    decreases n
{
    if n == 0 { x % 1024 } else { rec_mix((x + 7) % 1024, n - 1) }
}

spec fn alias_mix(x: nat, k: nat) -> nat {
    rec_mix(x + k, 40)
}

spec fn target_mix(x: nat, k: nat) -> nat {
    rec_mix(x + k, 40)
}

fn compute_one(x: u64, k: vartime u64 in 0..2) -> u64
    requires x < 500
    ensures result == alias_mix(x, k)
    stack(32)
{
    var acc: u64 := x + k
    var i: vartime u64 := 0
    while i < 40
        invariant i <= 40, acc < 1024, rec_mix(x + k, 40) == rec_mix(acc, 40 - i)
        decreases 40 - i
    {
        acc := (acc + 7) & 1023
        i := i + 1
    }
    return acc
}

extern "C" fn fill_pair_from_scalar_alias(out o: Pair, x: u64)
    requires x < 500
    ensures o.w0 == target_mix(x, 0),
            o.w1 == target_mix(x, 1)
    stack(128)
{
    let r0 = compute_one(x, 0)
    o.w0 := r0
    let r1 = compute_one(x, 1)
    o.w1 := r1
}
"""
        _pack_both(src, "fill_pair_from_scalar_alias")

    def test_25_rbelow_byte_sum_carry_chain_red_pack(self):
        # Regression for `prove.py:derive_divmod` Step 0.5 (multi-variable upper-bound cancellation):
        # reading 5 limbs `< 2^51` from an `&Fold` struct (`rbelow`) yields 8-byte sum bounds
        # `2^51 - 1 - (b0 + 256*b1 + ... + 2^56*b7) >= 0`; cancelling those 8-byte sums into the
        # 5-limb carry chain lets Step 1 prove exact `c == 1 => t1..t4 == 2^51` equalities directly.
        src = """
const M: u64 = 2251799813685247
const B: u64 = 2251799813685248

record Fold {
    x0: u64 in 0..B, x1: u64 in 0..B, x2: u64 in 0..B, x3: u64 in 0..B, x4: u64 in 0..B,
    c: u64 in 0..8,
}

spec fn c51(x: nat) -> nat { x / B }
spec fn r51(x: nat) -> nat { x % B }
spec fn pack0(x0: nat, x1: nat, x2: nat, x3: nat, x4: nat) -> nat {
    x0 + (x1 % 8192) * B
}
spec fn red_pack0(y0: nat, y1: nat, y2: nat, y3: nat, y4: nat) -> nat {
    if c51(y4 + c51(y3 + c51(y2 + c51(y1 + c51(y0 + 19))))) == 1 {
        pack0(
            r51(y0 + 19),
            r51(y1 + c51(y0 + 19)),
            r51(y2 + c51(y1 + c51(y0 + 19))),
            r51(y3 + c51(y2 + c51(y1 + c51(y0 + 19)))),
            r51(y4 + c51(y3 + c51(y2 + c51(y1 + c51(y0 + 19))))),
        )
    } else {
        pack0(y0, y1, y2, y3, y4)
    }
}

fn packword0(a: u64 in 0..B, b: u64 in 0..B, c: u64 in 0..B, d: u64 in 0..B, e: u64 in 0..B) -> u64
    ensures result == pack0(a, b, c, d, e)
    stack(32)
{
    return a + ((b & 8191) << 51)
}

extern "C" fn red0_from_struct(f: Fold) -> u64
    ensures result == red_pack0(f.x0, f.x1, f.x2, f.x3, f.x4)
    stack(128)
{
    let p = packword0(f.x0, f.x1, f.x2, f.x3, f.x4)
    frame var keep: u64 := p
    let t0 = f.x0 + 19
    let t1 = f.x1 + (t0 >> 51)
    let t2 = f.x2 + (t1 >> 51)
    let t3 = f.x3 + (t2 >> 51)
    let t4 = f.x4 + (t3 >> 51)
    frame var c: u64 := t4 >> 51
    let q = packword0(t0 & M, t1 & M, t2 & M, t3 & M, t4 & M)
    return select(c == 1, q, keep)
}
"""
        _pack_both(src, "red0_from_struct")

    def test_26_aligned_reads_of_nested_frame_results(self):
        # Both a nonzero offset and offset zero must recover the defining
        # call. A byte-by-byte reconstruction asks for a different proof.
        src = """
record Quad { a: u16, b: u16, c: u16, d: u16, }
spec fn piece(x: nat, i: nat) -> nat { if i == 0 { x % 256 } else { (x / 256) % 256 } }
spec fn chain(x: nat) -> nat { piece(piece(piece(x, 1), 0), 0) }
fn make(out o: Quad, x: u64)
    ensures o.a == piece(x, 0), o.b == piece(x, 1), o.c == 0, o.d == 0
{
    o.a := x & 255
    o.b := (x >> 8) & 255
    o.c := 0
    o.d := 0
}
fn next(out o: Quad, p: Quad)
    ensures o.a == piece(p.b, 0), o.b == piece(p.b, 1), o.c == 0, o.d == 0
{
    o.a := p.b & 255
    o.b := (p.b >> 8) & 255
    o.c := 0
    o.d := 0
}
fn last(p: Quad) -> u64 ensures result == piece(p.a, 0) { return p.a & 255 }
extern "C" fn read_chain(x: u64) -> u64 ensures result == chain(x) stack(128) {
    frame var p: Quad
    frame var q: Quad
    make(out p, x)
    next(out q, p)
    let v = last(q)
    return v
}
"""
        for bits in (16, 32, 64):
            with self.subTest(bits=bits):
                _pack_both(src.replace("u16", f"u{bits}"), "read_chain")

        partial = """
record Pair { a: u16, b: u16, }
fn make(out o: Pair) ensures o.a == 0, o.b == 1 {
    o.a := 0
    o.b := 1
}
extern "C" fn partial_cell() -> u64 ensures result == 1 stack(64) {
    frame var p: Pair
    make(out p)
    return p.b
}
"""
        _pack_both(partial, "partial_cell", check_same_id=False)

    def test_27_full_cancellation_leaves_no_variable(self):
        import prove
        # The bounds on x + 256*y + 65536*z cancel completely. Keep only
        # a negative constant as the last step of a refutation.
        lower = prove.parse_row("-7 1 256 65536")
        for hi in (6, 7, 8):
            upper = prove.parse_row(f"{hi} -1 -256 -65536")
            proof = prove.derive_divmod([upper, lower])
            self.assertEqual(proof is not None, hi < 7)

    def test_cancellation_charges_each_pair_before_adding_rows(self):
        import prove
        # Multiple cancellations compete for one slot. Separately check
        # that a contradiction in the last permitted pair still counts.
        rows = [prove.parse_row(s) for s in (
            "1 -1 -1", "1 -1 0 -1", "-2 1 1 1", "-2 1 0 1 1", "-2 1 1 0 1")]
        stats = [0]
        self.assertIsNone(prove.derive_divmod(rows, limit=1, stats=stats))
        self.assertEqual(stats, [len(rows) + 1])
        upper = prove.parse_row("1 -1 -1 -1")
        lower = prove.parse_row("-2 1 1 1")
        self.assertIsNone(prove.derive_divmod([upper, lower], limit=0))
        self.assertIsNotNone(prove.derive_divmod([upper, lower], limit=1))
        # The first candidate shares every column but has the wrong scale.
        # Looking at it must spend the only probe even though no row results.
        miss = prove.parse_row("1 -1 -2 -1")
        stats = [0]
        self.assertIsNone(prove.derive_divmod([miss, upper, lower], limit=1, stats=stats))
        self.assertEqual(stats, [4])
        self.assertIsNotNone(prove.derive_divmod([miss, upper, lower], limit=2))

    def test_28_use_held_arguments_before_expanding_limb_arithmetic(self):
        # Opening each limb instead of using the three intermediate results
        # forces a comparison that the caller has no reason to decide.
        src = """
record Vec { a0: u64, a1: u64, a2: u64, }
record Final { v: u64, }
spec fn limb(x: nat) -> nat { x % 256 }
spec fn part(a0: nat, a1: nat, a2: nat, i: nat) -> nat {
    if i == 0 { limb(a0) } else if i == 1 { limb(a1) } else { limb(a2) }
}
spec fn finish(a0: nat, a1: nat, a2: nat) -> nat { if limb(a0) == 1 { a1 } else { a0 } }
spec fn middle(a0: nat, a1: nat, a2: nat) -> nat {
    finish(part(part(a0,a1,a2,0), part(a0,a1,a2,1), part(a0,a1,a2,2), 0),
           part(part(a0,a1,a2,0), part(a0,a1,a2,1), part(a0,a1,a2,2), 1),
           part(part(a0,a1,a2,0), part(a0,a1,a2,1), part(a0,a1,a2,2), 2))
}
spec fn composed(a0: nat, a1: nat, a2: nat) -> nat {
    middle(part(a0,a1,a2,0), part(a0,a1,a2,1), part(a0,a1,a2,2))
}
fn first(out o: Vec, a0: u64, a1: u64, a2: u64)
    ensures o.a0 == part(a0,a1,a2,0), o.a1 == part(a0,a1,a2,1), o.a2 == part(a0,a1,a2,2)
{
    o.a0 := a0 & 255
    o.a1 := a1 & 255
    o.a2 := a2 & 255
}
fn again(out o: Vec, p: Vec)
    ensures o.a0 == part(p.a0,p.a1,p.a2,0), o.a1 == part(p.a0,p.a1,p.a2,1), o.a2 == part(p.a0,p.a1,p.a2,2)
{
    o.a0 := p.a0 & 255
    o.a1 := p.a1 & 255
    o.a2 := p.a2 & 255
}
fn last(out o: Final, p: Vec) ensures o.v == finish(p.a0,p.a1,p.a2) {
    o.v := select((p.a0 & 255) == 1, p.a1, p.a0)
}
extern "C" fn pipeline(out o: Final, a0: u64, a1: u64, a2: u64)
    ensures o.v == composed(a0,a1,a2) stack(512)
{
    frame var f: Vec
    frame var g: Vec
    frame var h: Vec
    frame var r: Final
    first(out f, a0, a1, a2)
    again(out g, f)
    again(out h, g)
    last(out r, h)
    o.v := r.v
}
"""
        with patch.dict(os.environ, ODE_PROVE_MAX_ASKS="80"):
            _pack_both(src, "pipeline")

    def test_29_match_a_frame_wrapper_to_its_scalar_definition(self):
        # The producer promises from_pair(p); the caller asks for inner(a,b).
        # Both forward to calc. The caller need not decide its conditional.
        src = """
record Pair { a: u64, b: u64, }
record Word { v: u64, }
spec fn part(x: nat, i: nat) -> nat { if i == 0 { x % 256 } else { (x / 256) % 256 } }
spec fn calc(a: nat, b: nat) -> nat { if a == 1 { b } else { a } }
spec fn from_pair(p: Pair) -> nat { calc(p.a,p.b) }
spec fn inner(a: nat, b: nat) -> nat { calc(a,b) }
spec fn final(x: nat, a: nat, b: nat) -> nat { (x % 2) + (a % 2) + (b % 2) }
spec fn mixpair(a: nat, b: nat) -> nat { final(inner(a,b),a,b) }
spec fn direct(x: nat) -> nat { mixpair(part(x,0),part(x,1)) }
fn start(out o: Pair, x: u64) ensures o.a == part(x,0), o.b == part(x,1) {
    o.a := x & 255
    o.b := (x >> 8) & 255
}
fn aux(out o: Word, p: Pair) ensures o.v == from_pair(p) {
    o.v := select(p.a == 1,p.b,p.a)
}
fn finish(out o: Word, p: Word, f: Pair) ensures o.v == final(p.v,f.a,f.b) {
    o.v := (p.v & 1) + (f.a & 1) + (f.b & 1)
}
extern "C" fn pipeline(out o: Word, x: u64) ensures o.v == direct(x) stack(256) {
    frame var p: Pair
    frame var q: Word
    frame var r: Word
    start(out p, x)
    aux(out q, p)
    finish(out r, q, p)
    o.v := r.v
}
"""
        with patch.dict(os.environ, ODE_PROVE_MAX_ASKS="18"):
            _pack_both(src, "pipeline")

    def test_30_probe_a_forwarding_goal_only_once(self):
        # After the conditional blocks the shortcut, try the ordinary
        # proof instead of retrying the chain after every scalar step.
        src = """
record Pair { a: u64, b: u64, }
spec fn part(x: nat, w: nat) -> nat { if w == 0 { x % 256 } else { x / 256 } }
spec fn choose(x: nat, y: nat, k: nat, w: nat) -> nat {
    if k == 1 { part(x,w) } else { part(y,w) }
}
fn split(out o: Pair, x: u64) ensures o == le_bytes(8, [part(x,i) for i in 0..2]) {
    o.a := x & 255
    o.b := x >> 8
}
extern "C" fn pipeline(out o: Pair, x: u64, y: u64, k: u64 in 0..2)
    ensures o == le_bytes(8, [choose(x,y,k,i) for i in 0..2]) stack(128)
{
    frame var a: Pair
    frame var b: Pair
    split(out a, x)
    split(out b, y)
    o.a := select(k == 1,a.a,b.a)
    o.b := select(k == 1,a.b,b.b)
}
"""
        with patch.dict(os.environ, ODE_PROVE_MAX_ASKS="80"):
            _pack_both(src, "pipeline")

    def test_31_open_the_other_end_of_a_held_element_alias(self):
        # Expanding with_pair first reads both fields of the frame argument.
        # This moves the goal index. The final open closes the proof directly.
        src = """
record Pair { x: u64, y: u64, }
spec fn combine(a: nat, b: nat, c: nat, d: nat, i: nat) -> nat {
    if i == 0 { (a % 256) + (c % 256) } else { (b % 256) + (d % 256) }
}
spec fn with_pair(a: Pair, b: Pair, i: nat) -> nat {
    combine(a.x, a.y, b.x, b.y, i)
}
spec fn with_constants(x: nat, y: nat, i: nat) -> nat {
    combine(x, y, 7, 3, i)
}
fn init(out o: Pair, x: u64, y: u64) ensures o.x == x, o.y == y {
    o.x := x
    o.y := y
}
fn add(out o: Pair, a: Pair, b: Pair)
    ensures o == le_bytes(8, [with_pair(a,b,i) for i in 0..2])
{
    o.x := (a.x & 255) + (b.x & 255)
    o.y := (a.y & 255) + (b.y & 255)
}
fn pipeline(out o: Pair, a: Pair)
    ensures o == le_bytes(8, [with_constants(a.x,a.y,i) for i in 0..2])
{
    frame var b: Pair
    init(out b, 7, 3)
    add(o, a, b)
}
extern "C" fn entry(out o: Pair, a: Pair)
    ensures o == le_bytes(8, [with_constants(a.x,a.y,i) for i in 0..2]) stack(128)
{
    pipeline(o, a)
}
"""
        with patch.dict(os.environ, ODE_PROVE_MAX_ASKS="32"):
            _pack_both(src, "entry")

    def test_alias_retry_follows_the_same_goal_operand(self):
        import prove
        # Adding a fact shifts both goal calls. The old index still has
        # the goal flag, but now names the recursive left operand.
        def reply(n):
            return prove.parse_reply(
                f"need spec\nc {n+2}\nm goal same left {n} right {n+1}\n"
                "d 0 held 0 1 1 0\n" + ("d 1 alias 0 0 1 0\n" if n == 2 else "") +
                f"d {n} left 1 0 0 1\nd {n+1} right 1 0 0 0")

        class Session:
            spec_max_open = 1
            finished = prove.Prover.finished

            def ask(self, path):
                return "need held" if len(path) == 1 else "shown"

            def _expose_aliases(self, path, state):
                return path + ["t open 0"], reply(2)

        path, _ = prove.Prover._try_alias_chain(Session(), [], reply(1), 2)
        self.assertEqual(path, ["t open 0", "t open 3"])

    def test_32_diagnostics_use_spec_functions_and_prefix_invariants(self):
        import ode_tool
        import ode_hl
        spec = """
const K: u64 = 7
spec fn other(i: nat) -> nat { if i == K { 0 } else { 2 } }
spec fn outer(i: nat) -> nat { guard(i) }
spec fn guard(i: nat) -> nat {
    if i == K { 1 } else { 0 }
}
fn outside(i: vartime u64) -> vartime u64 ensures result == 0 {
    if i == K { return 0 }
    return 0
}
"""
        contract = {"leaves": [{"name": "dst", "expr": "outer(i)"}]}
        hits = ode_tool._matching_spec_comparisons(spec, [[-7, 1]], contract, {"i"})
        self.assertEqual(hits, ["spec fn guard: if i == K { 1 } else { 0 }  (K = 7)"])
        hint = ode_tool._diagnostic_hint("a byte of the run is not known written", "arm64", contract=contract)
        self.assertIn("ensures dst == ...", hint)
        self.assertIn("invariant dst[0..i] == ...[0..i]", hint)

    def test_33_pack_checks_the_supplied_proof_even_for_one_function(self):
        src = """extern "C" fn twice(x: u64 in 0..8) -> u64 in 0..15
    ensures result == x + x
    stack(0)
{
    return x + x
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                source = os.path.join(td, "twice.ode")
                obj = os.path.join(td, "twice.o")
                donor = os.path.join(td, "other.o")
                with open(source, "w") as f:
                    f.write(src)

                def pack(existing=None):
                    return ode_audit.pack_verified(source, obj, target=arch,
                                                   verifier="both", proof_from=existing)

                control = pack()
                self.assertEqual(control["verdict"], "shown", control)
                complete = delivered.proof_of(obj).decode()
                self.assertIn("\nq ", complete)
                with open(obj, 'rb') as f:
                    library = f.read()
                self.assertEqual(pack(obj)["verdict"], "shown")
                with open(obj, 'rb') as f:
                    self.assertEqual(f.read(), library)
                header = "fn {0}\nfor {0}\n".format(control["symbol"])
                qline = next(line for line in complete.splitlines() if line.startswith("q ") and " | " in line)
                lhs, _, rhs = qline.partition(" | ")
                parts = rhs.split()
                parts[1] = str(int(parts[1]) + 1)
                changed = complete.replace(qline, lhs + " | " + " ".join(parts), 1)
                for supplied in (header, changed):
                    variant = altered(library, body=supplied.encode())
                    with open(donor, "wb") as f:
                        f.write(variant)
                    result = pack(donor)
                    self.assertNotEqual(result["verdict"], "shown")
                    self.assertNotEqual(result["binary_b32"], control["binary_b32"])
                    self.assertEqual(result["binary_b32"], ode_canon.blake3_b32(variant))
                    for name in ("lean", "rust"):
                        answer = result["verifiers"][name]
                        self.assertEqual(answer["returncode"], 1, answer)
                        if supplied == changed:
                            self.assertIn("arithmetic", answer["output"])
                    with open(obj, 'rb') as f:
                        self.assertEqual(f.read(), library)
                    self.assertEqual(delivered.proof_of(donor).decode(), supplied)


    def test_proof_display_uses_written_divisor_and_floor(self):
        import ode_proof_view as view
        # The first cut gives x >= 1. Truncation would give x >= 0.
        # The second cut intentionally uses a divisor smaller than the gcd.
        row_dict = [[-1, 2], [0, -2]]
        records = [(1, 'q 0 1 | 0 1 0 1 4 1 1 1 1 2 2 2 3 1 1'.split())]
        rows = view._detail(records, 'need branch\nfs -1 0:2\nfs 0 0:-2', row_dict)['derivation']
        self.assertEqual([r['fact'] for r in rows[2:]], ['v0 >= 1', '2*v0 <= 0', '-2 >= 0'])
        self.assertIn('floor', rows[2]['reason'])

    def test_34_arithmetic_records_at_every_proof_boundary(self):
        import proof_cache
        import prove
        import session
        import statement
        import subprocess
        # The specification advice channel still reports candidate pairs.
        self.assertEqual(prove.parse_reply("need spec\np 1 3 2 4").same_pairs, ((1, 3), (2, 4)))
        src = '''extern "C" fn twice(x: u64 in 0..8) -> u64 in 0..15
    ensures result == x + x
    stack(0)
{
    return x + x
}
'''
        for arch in ARCHES:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                source, obj, proof, stmt = [os.path.join(td, "twice." + ext)
                                            for ext in ("ode", "o", "proof", "statement")]
                with open(source, "w") as f:
                    f.write(src)
                canon = ode_canon.canonicalize_ode(src, "twice", target=arch)
                cid, name = canon["contract_id"], canon["symbol"]
                control = ode_audit.pack_verified(source, obj, target=arch, verifier="both")
                self.assertEqual(control["verdict"], "shown")
                self.assertEqual(control["contract_b32"], cid)
                asked, header, *body = delivered.proof_of(obj).decode().splitlines()
                self.assertEqual((asked, header), ("fn " + name, "for " + name))
                self.assertEqual([l.split()[0] for l in body[:4]], ["d", "d", "q", "d"])
                a, b, q0, *rest = body
                spec = ode_canon.bind_symbol(canon["canonical"], name)
                with open(stmt, "w") as f:
                    f.write("\n".join(statement.statement(spec, [(obj, name)])) + "\n")
                table = statement.table_for(stmt)

                def audit(lines):
                    put_proof(obj, ("\n".join([asked, header] + lines) + "\n").encode())
                    return ode_audit.audit_binary(obj, contract=cid, verifier="both")

                # Membership is not consumption. Repeating a premise ID in `q`
                # does not change either of the two local indices in this step.
                lhs, sep, rhs = q0.partition(" | ")
                dup = audit([a, b, f"{lhs} 0{sep}{rhs}"] + rest)
                self.assertEqual(dup["verdict"], "shown", dup)
                self.assertTrue(all(v["ok"] for v in dup["verifiers"].values()))
                for lines, reason in [
                    (["p 999999"] + body, "p 999999"),
                    (body + ["p"], "p"),
                    ([a + " 99:0"] + body[1:], "zero"),
                    (["d 0 5:1 3:1"] + body, "increasing"),
                    (["q"] + body, "refused"),
                    (["q | 0 1 0 1 1"] + body, "no premise"),
                    ([a, b, "q 0 1 | 0 1 1 1"] + rest, "step"),
                    (["q 99"] + body, "row id"),
                    (["r 0"] + body, "r 0"),
                    (["s 0 1 0 1 1"] + body, "s 0"),
                ]:
                    with self.subTest(reason=reason):
                        result = audit(lines)
                        self.assertNotEqual(result["verdict"], "shown")
                        for label in ("lean", "rust"):
                            v = result["verifiers"][label]
                            self.assertFalse(v["ok"], v)
                            self.assertEqual(v["returncode"], 1, v)
                            self.assertIn(reason, v["output"])

                def lookup(lines):
                    proof_cache.store(td, "candidate", {}, lines)
                    return proof_cache.lookup_verified(td, "candidate", {}, session.EXE, table, stmt, name)

                self.assertEqual(lookup(body), body)
                self.assertIsNone(lookup(["p 0"] + body))
                self.assertIsNone(lookup(body + ["q 99"]))
                # A batch with an out-of-range row ID or an extra `for` section
                # must be refused cleanly without closing the session.
                cmd = [session.EXE, "--only", table, stmt, proof, name]
                with open(proof, "w") as f:
                    f.write(header + "\n" + "\n".join(body + ["q 99"]) + "\n")
                initial = subprocess.run(cmd, text=True, capture_output=True)
                self.assertEqual(initial.returncode, 2, initial.stdout)
                self.assertIn("row id", initial.stdout)
                with open(proof, "w") as f:
                    f.write(header + "\n")
                batch = "lines " + str(len(body)+1) + "\n" + "\n".join(body + ["q 99"]) + "\n"
                reply = subprocess.run(cmd, input=batch, text=True, capture_output=True, check=True)
                self.assertIn("row id", reply.stdout)
                self.assertNotIn("shown", reply.stdout)
                # In --only mode the other function needs no header, but
                # a batch for this function cannot add a section for it.
                with open(stmt, 'a') as f:
                    f.write('fn g\n' + ('machine arm64\ni 0 4 .ret\n' if arch == 'arm64' else 'i 0 1 .ret\n'))
                    f.write('stack 0\n')
                batch = f'lines {len(body)+1}\n' + '\n'.join(body + ['for g']) + '\n'
                reply = subprocess.run(cmd, input=batch, text=True, capture_output=True, check=True)
                self.assertIn('a batch cannot start another function', reply.stdout)
                self.assertNotIn('shown', reply.stdout)


    def test_35_audit_follows_one_snapshot_per_input(self):
        # A build may move its outputs while an audit is running. Once
        # read, the bytes that determined the digest must also determine
        # coverage, the decoded instructions and the reported sizes.
        src = 'extern "C" fn keep(x: u64) -> u64 ensures result == x stack(0) { return x }\n'
        for arch in ARCHES:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                source, obj = [os.path.join(td, 'keep.' + ext) for ext in ('ode', 'o')]
                with open(source, 'w') as f:
                    f.write(src)

                def pack(supplied=None):
                    return ode_audit.pack_verified(source, obj, target=arch,
                                                   verifier='both', proof_from=supplied)

                control = pack()
                self.assertEqual(control['verdict'], 'shown', control)
                read = ode_audit.File.of

                def collect(data):
                    if os.path.exists(obj):
                        os.rename(obj, obj + '.saved')
                    return read(data)

                # Rotate the library as soon as the reader takes its snapshot. The report and what the
                # verifiers are given must all follow the same read.
                original = delivered.proof_of(obj)
                crlf = original.replace(b'\n', b'\r\n')
                self.assertNotEqual(len(crlf), len(original))
                for evidence in (original, crlf):
                    put_proof(obj, evidence)
                    with open(obj, 'rb') as f:
                        digest = ode_canon.blake3_b32(f.read())
                    with self.subTest(changed=evidence != original), patch.object(ode_audit.File, 'of', collect):
                        r = ode_audit.audit_binary(obj, contract=control['contract_b32'], verifier='both')
                        self.assertFalse(os.path.exists(obj))
                        os.rename(obj + '.saved', obj)
                        self.assertEqual(r['verdict'], 'shown', r['errors'])
                        self.assertEqual((r['binary_b32'], r['proof_bytes'], r['code']), (digest, len(evidence), control['code']))
                        self.assertEqual({k: v['ok'] for k, v in r['verifiers'].items()}, {'lean': True, 'rust': True})

                # The proof of another library, exactly as it is there.
                supplied = os.path.join(td, 'supplied.o')
                with open(obj, 'rb') as f, open(supplied, 'wb') as g:
                    g.write(altered(f.read(), body=crlf))
                result = pack(supplied)
                self.assertEqual((result['verdict'], result['proof_bytes']), ('shown', len(crlf)), result)
                self.assertEqual(delivered.proof_of(obj), crlf)

    def test_36_audit_demands_the_supplied_proof_even_for_one_leaf(self):
        import prove
        text = 'extern "C" fn keep(x: u64) -> u64 ensures result == x stack(0) { return x }\n'
        for arch in ARCHES:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                src, obj, proof = (os.path.join(td, 'keep.' + ext) for ext in ('ode', 'o', 'proof'))
                with open(src, 'w') as f:
                    f.write(text)
                r = ode_audit.pack_verified(src, obj, target=arch, verifier='both')
                cid = r['contract_b32']
                header = delivered.proof_of(obj)
                self.assertEqual(header, f'fn accord_{cid}\nfor accord_{cid}\n'.encode())
                with open(obj, 'rb') as f:
                    library = f.read()
                with patch.object(prove, 'prove', side_effect=AssertionError('proof search in audit')) as search:
                    def audit():
                        return ode_audit.audit_binary(obj, contract=cid, verifier='both')

                    self.assertFalse(os.path.exists(proof))
                    with open(proof, 'wb') as f:
                        f.write(b'wrong')
                    self.assertEqual(audit()['verdict'], 'shown')
                    # A valid detached copy cannot rescue a damaged library.
                    with open(proof, 'wb') as f:
                        f.write(header)
                    for variant in (altered(library, sh_name=0), altered(library, type=8),
                                    altered(library, flags=2), altered(library, flags=4)):
                        with open(obj, 'wb') as f:
                            f.write(variant)
                        missing = audit()
                        self.assertEqual(missing['verdict'], 'refused')
                        self.assertIn('.accord.proof', str(missing['errors']))
                    with open(obj, 'wb') as f:
                        f.write(altered(library, body=b''))
                    blank = audit()
                    for label in ('lean', 'rust'):
                        answer = blank['verifiers'][label]
                        self.assertFalse(answer['ok'], answer)
                        self.assertIn('the proof is of other functions', answer['output'])
                    put_proof(obj, header + b'\xff')
                    broken = audit()
                    self.assertNotEqual(broken['verdict'], 'shown')
                    self.assertEqual(broken['proof_bytes'], len(header) + 1)
                    for label in ('lean', 'rust'):
                        answer = broken['verifiers'][label]
                        self.assertFalse(answer['ok'], answer)
                        self.assertEqual(answer['returncode'], 1)
                        self.assertIn('UTF-8', answer['output'])
                    search.assert_not_called()

    def test_scalar_spec_let_retained_shadowing_and_strictness(self):
        """Step B: scalar `spec fn` retains `let`, handles shadowing, and evaluates strictly."""
        src_ok = """
spec fn bump(x: nat) -> nat { x + 1 }

spec fn quad_let(buf: []u8, i: nat) -> nat
{
    let a = bump(i)
    let a = a + a
    if i < buf.len {
        let buf = buf[i]
        a + buf
    } else {
        a
    }
}

spec fn comp_shadow(x: nat) -> [4]u8
{
    let i = x + 3
    [(i + j) % 256 for j in 0..4]
}

extern "C" fn eval_quad(buf: []vartime u8, i: vartime u64 in 0..1000000) -> vartime u64
    requires buf.len <= 1000000
    ensures result == quad_let(buf, i)
    stack(0)
{
    let a = i + 1
    let a = a + a
    if i < buf.len {
        let b: vartime u64 = buf[i]
        return a + b
    }
    return a
}
"""
        src_comp = """
spec fn comp_outer_i(x: nat) -> [4]u8
{
    let i = x + 3
    let base = i
    [(base + i) % 256 for i in 0..4]
}

extern "C" fn eval_comp(out dst: [4]vartime u8, x: vartime u64 in 0..100)
    ensures dst == comp_outer_i(x)
    stack(0)
{
    let base = x + 3
    dst[0] := base
    dst[1] := base + 1
    dst[2] := base + 2
    dst[3] := base + 3
}
"""
        src_oob_let = """
spec fn oob_before_guard(buf: []u8, i: nat) -> nat
{
    let v = buf[i]
    if i < buf.len { v } else { 0 }
}

extern "C" fn read_safe(buf: []vartime u8, i: vartime u64 in 0..1000000) -> vartime u64
    requires buf.len <= 1000000
    ensures result == oob_before_guard(buf, i)
    stack(0)
{
    if i < buf.len {
        let b: vartime u64 = buf[i]
        return b
    }
    return 0
}
"""
        with tempfile.TemporaryDirectory() as td:
            p_ok = os.path.join(td, "quad_let.ode")
            with open(p_ok, "w", encoding="utf-8") as f:
                f.write(src_ok)
            canon = ode_canon.canonicalize_file(p_ok, contract_name="eval_quad")["canonical"]
            # Scalar `let` bindings must be retained in canonical `.acc` (no AST duplication).
            self.assertIn("let v0 = ", canon)
            self.assertEqual(canon.count("f0(a1)"), 1, canon)
            for arch in ("x86_64", "arm64"):
                obj = os.path.join(td, f"quad_let_{arch}.o")
                res = ode_audit.pack_verified(p_ok, obj, target=arch, verifier="both")
                self.assertEqual(res["verdict"], "shown", (arch, res))
                aud = ode_audit.audit_binary(obj, contract=res["contract_b32"], verifier="both")
                self.assertEqual(aud["verdict"], "shown", (arch, aud))

            p_comp = os.path.join(td, "comp_shadow.ode")
            with open(p_comp, "w", encoding="utf-8") as f:
                f.write(src_comp)
            for arch in ("x86_64", "arm64"):
                obj = os.path.join(td, f"comp_{arch}.o")
                res = ode_audit.pack_verified(p_comp, obj, target=arch, verifier="both")
                self.assertEqual(res["verdict"], "shown", (arch, res))

            # Strict `let`: evaluating `buf[i]` before `i < buf.len` must be refused.
            p_oob = os.path.join(td, "oob_let.ode")
            with open(p_oob, "w", encoding="utf-8") as f:
                f.write(src_oob_let)
            obj_oob = os.path.join(td, "oob_let.o")
            with self.assertRaises(ode_audit.PackProofError):
                ode_audit.pack_verified(p_oob, obj_oob, target="x86_64", verifier="both")

    def test_multibyte_array_spec_index_struct_trace_and_same_fallback(self):
        """Causal tests for three Report 273 compiler/prover fixes:
        1. `a[i]` on byte-backed `[N]u64` / `[N]u16` in specs lowers to little-endian word reads (`a.u64(8 * i)` / `a.u16(2 * i)`), not byte `i`.
        2. Structs whose fields are all `trace` propagate `trace` cleanly to `Struct` parameters, while mixed structs stay out of the trace.
        3. `_drain_need_same(..., allow_full=True)` on `t same` settles multi-quotient argument equalities (e.g. 254-bit shift-and-add)."""
        # 1. `[2]u64` and `[4]u16` indexing in `spec fn` & `ensures` (const & dynamic index)
        src_u64 = """
spec fn sum_u64_2(a: [2]u64) -> nat {
    a[0] + a[1]
}

extern "C" fn add_u64_arr(p: [2]vartime u64) -> vartime u64
    requires p[0] < 1000000, p[1] < 1000000
    ensures result == sum_u64_2(p)
    stack(32)
{
    let a = p[0]
    let b = p[1]
    return a + b
}
"""
        src_u16 = """
extern "C" fn pick_u16(p: [4]vartime u16, k: vartime u64 in 0..4) -> vartime u64
    ensures result == p[k]
    stack(32)
{
    let v: vartime u64 = p[k]
    return v
}
"""
        src_u64_wrong = """
extern "C" fn bad_u64_idx(p: [2]vartime u64) -> vartime u64
    ensures result == p[1]
    stack(32)
{
    return p[0]
}
"""
        # 2. All-trace struct parameter propagation + mixed-trace struct stays oblivious
        src_trace_struct = """
record TracePair { hi: vartime u64, lo: vartime u64 }

extern "C" fn cmp_pair(a: TracePair, b: TracePair) -> vartime u64 in 0..2
    ensures result == (if a.hi > b.hi { 1 } else { 0 })
    stack(32)
{
    if a.hi > b.hi {
        return 1
    }
    return 0
}
"""
        src_mixed_struct = """
record MixedPair { pub_x: vartime u64, sec_y: u64 }

extern "C" fn leak_mixed(m: MixedPair) -> vartime u64 in 0..2
    ensures result == (if m.sec_y == 0 { 1 } else { 0 })
    stack(32)
{
    if m.sec_y == 0 {
        return 1
    }
    return 0
}
"""
        # 3. 254-bit shift-step congruence (`t same` with two 125/127-bit quotient relations)
        P64, B125, B127 = 1 << 64, 1 << 125, 1 << 127
        M61, M62, M63 = (1 << 61) - 1, 1 << 62, (1 << 63) - 1
        src_same_q = f"""
record U256 {{ w3: vartime u64, w2: vartime u64, w1: vartime u64, w0: vartime u64 }}

spec fn shl_steps(bh: nat, bl: nat, rem: nat) -> nat
    decreases rem
{{
    if rem == 0 {{ bh }}
    else {{
        let nbh = (bh % {B125}) * 2 + (bl / {B127})
        let nbl = (bl % {B127}) * 2
        shl_steps(nbh, nbl, rem - 1)
    }}
}}

extern "C" fn run_shl_steps(x: U256, n: vartime u64 in 0..255) -> vartime u64
    requires x.w3 < {M62}
    ensures result == shl_steps(x.w3 * {P64} + x.w2, x.w1 * {P64} + x.w0, n) / {P64}
    stack(128)
{{
    var x3: vartime u64 := x.w3
    var x2: vartime u64 := x.w2
    var x1: vartime u64 := x.w1
    var x0: vartime u64 := x.w0
    for i in 0..n
        invariant x3 < {M62}
        invariant shl_steps(x.w3 * {P64} + x.w2, x.w1 * {P64} + x.w0, n)
                  == shl_steps(x3 * {P64} + x2, x1 * {P64} + x0, n - i)
    {{
        let xc2 = x2 >> 63
        let xc1 = x1 >> 63
        let xc0 = x0 >> 63
        x3 := ((x3 & {M61}) << 1) + xc2
        x2 := ((x2 & {M63}) << 1) + xc1
        x1 := ((x1 & {M63}) << 1) + xc0
        x0 := (x0 & {M63}) << 1
    }}
    return x3
}}
"""
        with tempfile.TemporaryDirectory() as td:
            for name, src in [
                ("u64_arr", src_u64),
                ("u16_arr", src_u16),
                ("trace_struct", src_trace_struct),
                ("same_q", src_same_q),
            ]:
                p = os.path.join(td, f"{name}.ode")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(src)
                cids = set()
                for arch in ("x86_64", "arm64"):
                    obj = os.path.join(td, f"{name}_{arch}.o")
                    res = ode_audit.pack_verified(p, obj, target=arch, verifier="both")
                    self.assertEqual(res["verdict"], "shown", (name, arch, res))
                    aud = ode_audit.audit_binary(obj, contract=res["contract_b32"], verifier="both")
                    self.assertEqual(aud["verdict"], "shown", (name, arch, aud))
                    cids.add(res["contract_b32"])
                self.assertEqual(len(cids), 1, (name, cids))

            # Negative control: `p[1]` really reads word 1, not word 0 / byte 1.
            p_bad = os.path.join(td, "bad_u64.ode")
            with open(p_bad, "w", encoding="utf-8") as f:
                f.write(src_u64_wrong)
            with self.assertRaises(ode_audit.PackProofError):
                ode_audit.pack_verified(p_bad, os.path.join(td, "bad_u64.o"), target="x86_64", verifier="both")

            # Negative control: mixed-trace struct parameter must stay out of the trace.
            with self.assertRaises(ode2_type.Ode2TypeErr):
                ode2_lower.lower_ode2_source(src_mixed_struct, "mixed.ode")

    def test_sub64_high_minuend_dual_isa(self):
        """`sub64` keeps minuends >= 3*2^62 as non-negative u64 (not negative), matching `add64`."""
        src_ok = """
extern "C" fn sub_max(m: vartime u64) -> vartime u64
    ensures result == 18446744073709551615 - m
    stack(32)
{
    return 18446744073709551615 - m
}

extern "C" fn sub_hi_bound(a: vartime u64, b: vartime u64) -> vartime u64
    requires a + b < 100
    ensures result == 13835058055282163712 - a
    stack(32)
{
    return 13835058055282163712 - a
}
"""
        src_bad = """
extern "C" fn sub_hi_underflow(a: vartime u64) -> vartime u64
    ensures result == 13835058055282163712 - a
    stack(32)
{
    return 13835058055282163712 - a
}
"""
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "sub_hi.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_ok)
            for fn_name in ("sub_max", "sub_hi_bound"):
                cids = set()
                for arch in ("x86_64", "arm64"):
                    obj = os.path.join(td, f"{fn_name}_{arch}.o")
                    res = ode_audit.pack_verified(p, obj, fn_name=fn_name, target=arch, verifier="both")
                    self.assertEqual(res["verdict"], "shown", (fn_name, arch, res))
                    self.assertTrue(res["verifiers"]["lean"]["ok"])
                    self.assertTrue(res["verifiers"]["rust"]["ok"])
                    aud = ode_audit.audit_binary(obj, contract=res["contract_b32"], verifier="both")
                    self.assertEqual(aud["verdict"], "shown", (fn_name, arch, aud))
                    cids.add(res["contract_b32"])
                self.assertEqual(len(cids), 1, (fn_name, cids))

            # Negative control: without an upper bound on `a`, `3*2^62 - a` can underflow and must be refused.
            p_bad = os.path.join(td, "sub_bad.ode")
            with open(p_bad, "w", encoding="utf-8") as f:
                f.write(src_bad)
            for arch in ("x86_64", "arm64"):
                with self.assertRaises(ode_audit.PackProofError):
                    ode_audit.pack_verified(p_bad, os.path.join(td, f"bad_{arch}.o"), target=arch, verifier="both")

    def test_self_recursive_private_arg_clobber_dual_isa(self):
        """A private recursive helper that calls another wide private helper must treat clobbered private arg
        registers as clobbered across self-calls rather than leaving call-live parameters not saved."""
        src_ok = """
spec fn fsum(s: []u8, a: nat, b: nat, c: nat, d: nat, e: nat, f: nat, g: nat, n: nat) -> nat
    decreases n
{
    if n == 0 {
        if a < s.len { (s[a] + b + c + d + e + f + g) % 1024 } else { 0 }
    } else {
        (fsum(s, a, b, c, d, e, f, g, n - 1) + fsum(s, a, b, c, d, e, f, g, n - 1)) % 1024
    }
}

fn wide_add_mod(x0: vartime u64 in 0..1000000, x1: vartime u64 in 0..1000000, x2: vartime u64 in 0..1000000, x3: vartime u64 in 0..1000000,
                x4: vartime u64 in 0..1000000, x5: vartime u64 in 0..1000000, x6: vartime u64 in 0..1000000, x7: vartime u64 in 0..1000000,
                x8: vartime u64 in 0..1000000, x9: vartime u64 in 0..1000000) -> vartime u64 in 0..1024
    ensures result == (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) % 1024
    stack(64)
{
    return (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) & 1023
}

fn rec_sum(s: []vartime u8,
           frame a: vartime u64 in 0..1000, frame b: vartime u64 in 0..1000, frame c: vartime u64 in 0..1000,
           frame d: vartime u64 in 0..1000, frame e: vartime u64 in 0..1000, frame f: vartime u64 in 0..1000,
           frame g: vartime u64 in 0..1000, frame n: vartime u64 in 0..8) -> vartime u64 in 0..1024
    requires s.len <= 1000
    decreases n
    ensures result == fsum(s, a, b, c, d, e, f, g, n)
    stack(512 + 256 * n)
{
    if n == 0 {
        if a < s.len {
            let v: vartime u64 = s[a]
            return wide_add_mod(v, b, c, d, e, f, g, 0, 0, 0)
        }
        return 0
    }
    frame let r1 = rec_sum(s, a, b, c, d, e, f, g, n - 1)
    let r2 = rec_sum(s, a, b, c, d, e, f, g, n - 1)
    return wide_add_mod(r1, r2, 0, 0, 0, 0, 0, 0, 0, 0)
}

extern "C" fn top_rec(s: []vartime u8, n: vartime u64 in 0..8) -> vartime u64 in 0..1024
    requires s.len <= 1000
    ensures result == fsum(s, 0, 1, 2, 3, 4, 5, 6, n)
    stack(4096)
{
    return rec_sum(s, 0, 1, 2, 3, 4, 5, 6, n)
}
"""
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "rec_clob.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_ok)
            cids = set()
            for arch in ("x86_64", "arm64"):
                obj = os.path.join(td, f"rec_{arch}.o")
                res = ode_audit.pack_verified(p, obj, fn_name="top_rec", target=arch, verifier="both")
                self.assertEqual(res["verdict"], "shown", (arch, res))
                self.assertTrue(res["verifiers"]["lean"]["ok"])
                self.assertTrue(res["verifiers"]["rust"]["ok"])
                aud = ode_audit.audit_binary(obj, contract=res["contract_b32"], verifier="both")
                self.assertEqual(aud["verdict"], "shown", (arch, aud))
                cids.add(res["contract_b32"])
            self.assertEqual(len(cids), 1, cids)

            # Negative control: adding a third call-live register parameter (`out`) when only two
            # non-arg callee-saved registers remain on x86_64 must fail at compile time with HLErr,
            # never emit code that leaves `s_len` in a self-clobbered private argument register.
            src_overflow = src_ok.replace(
                "fn rec_sum(s: []vartime u8,",
                "fn rec_sum(out dst: [1]vartime u8, s: []vartime u8,",
            ).replace(
                "return rec_sum(s,",
                "frame var tmp: [1]vartime u8\n    return rec_sum(out tmp, s,",
            ).replace(
                "rec_sum(s, a, b, c, d, e, f, g, n - 1)",
                "rec_sum(out dst, s, a, b, c, d, e, f, g, n - 1)",
            ).replace(
                "    frame let r1 = rec_sum(",
                "    dst[0] := 0\n    frame let r1 = rec_sum(",
            )
            p_ov = os.path.join(td, "rec_ov.ode")
            with open(p_ov, "w", encoding="utf-8") as f:
                f.write(src_overflow)
            with self.assertRaises(Exception) as cm:
                ode_audit.pack_verified(p_ov, os.path.join(td, "rec_ov.o"), fn_name="top_rec", target="x86_64", verifier="both")
            self.assertIn("no free call-preserved register remains", str(cm.exception))

    def test_39_contextual_step_keyword(self):
        # `step` is contextual only in `for i in lo..hi step K`, so identifiers named
        # `step` work cleanly in functions, parameters, locals, and loop upper bounds.
        src = '''
fn step(step: vartime u64 in 0..16) -> vartime u64
    ensures result == step
    stack(16)
{
    var acc: vartime u64 := 0
    for i in 0..step step 1
        invariant i <= step, acc == i
        decreases step - i
    {
        acc := acc + 1
    }
    return acc
}

extern "C" fn use_step(n: vartime u64 in 0..8) -> vartime u64
    ensures result == n * 2
    stack(32)
{
    let step = n * 2
    return step(step)
}
'''
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "ctx_step.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    p, os.path.join(td, f"ctx_step_{arch}.o"),
                    fn_name="use_step", target=arch, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))
        # Negative control: non-integer stride after contextual `step` is rejected.
        bad = src.replace("step 1", "step step")
        with self.assertRaises(Exception):
            ode2_parse.parse_ode2(bad, "bad_step.ode")

    def test_40_multi_error_and_demangled_proof_error(self):
        # 1. Multi-error HL lowering pass: two reachable helpers exceeding stack(0)
        # are BOTH reported in a single pass, while an unreachable helper's error is omitted.
        src_multi_hl = '''
fn bad_a(n: vartime u64 in 0..8) -> vartime u64
    ensures result == n
    stack(0)
{
    frame var t: vartime u64 := n
    return t
}

fn bad_b(n: vartime u64 in 0..8) -> vartime u64
    ensures result == n
    stack(0)
{
    frame var t: vartime u64 := n
    return t
}

fn unused_bad(n: vartime u64 in 0..8) -> vartime u64
    ensures result == n
    stack(0)
{
    frame var t: vartime u64 := n
    return t
}

extern "C" fn top_multi(n: vartime u64 in 0..8) -> vartime u64
    ensures result == n + n
    stack(64)
{
    let a = bad_a(n)
    let b = bad_b(n)
    return a + b
}
'''
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "multi_hl.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_multi_hl)
            with self.assertRaises(Exception) as cm:
                ode_audit.pack_verified(p, os.path.join(td, "m.o"), fn_name="top_multi", target="x86_64", verifier="both")
            msg = str(cm.exception)
            self.assertIn("bad_a", msg)
            self.assertIn("bad_b", msg)
            self.assertNotIn("unused_bad", msg)

        # 2. Multi-error DirectLowerer pass: two functions with lowering errors reported together.
        src_multi_low = '''
fn low_a(x: vartime u64) -> vartime u64
    stack(0)
{
    return x
}

fn low_b(x: vartime u64) -> vartime u64
    stack(0)
{
    return x
}
'''
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "multi_low.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_multi_low)
            with self.assertRaises(Exception) as cm:
                ode_audit.pack_verified(p, os.path.join(td, "l.o"), fn_name="low_b", target="x86_64", verifier="both")
            msg = str(cm.exception)
            self.assertIn("low_a", msg)
            self.assertIn("low_b", msg)

        # 3. Demangled helper name + rich format_diagnostic() on PackProofError (never raw `h0`).
        # `helper_fail` is concretely true (passes prefilter) but lacks the loop invariant,
        # so `odeprove` fails on `h0` and must report `helper_fail` (not `h0`).
        src_bad_pf = '''
fn helper_fail(n: vartime u64 in 0..8) -> vartime u64
    ensures result == n
    stack(32)
{
    var s: vartime u64 := 0
    for i in 0..n
        invariant i <= n
        decreases n - i
    {
        s := s + 1
    }
    return s
}

extern "C" fn top_pf(n: vartime u64 in 0..8) -> vartime u64
    ensures result == n
    stack(64)
{
    return helper_fail(n)
}
'''
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "bad_pf.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_bad_pf)
            with self.assertRaises(ode_audit.PackProofError) as cm:
                ode_audit.pack_verified(p, os.path.join(td, "p.o"), fn_name="top_pf", target="x86_64", verifier="both")
            raw_str = str(cm.exception)
            diag_str = cm.exception.format_diagnostic()
            self.assertIn("helper_fail", raw_str)
            self.assertNotIn(" h0 ", raw_str)
            self.assertIn("helper_fail", diag_str)
            self.assertIn("bad_pf.ode", diag_str)

    def test_41_round2_mode_syntax_gates(self):
        """Causal equivalence and negative gates from `paper/PROPOSALS/ode-mode-syntax.md`."""
        # 1. Per-type `vartime` on slices, bounded scalars, and return types canonicalizes cleanly.
        src_vt = '''
extern "C" fn pick_max(a: []vartime u8, k: vartime u64 in 0..8) -> vartime u64
    requires a.len >= 8
    ensures result == if a[k] > 5 { a[k] } else { 5 }
    stack(0)
{
    let v: u64 = a[k]
    if v > 5 { return v }
    return 5
}
'''
        res_map = _pack_both(src_vt, "pick_max")
        for arch, res in res_map.items():
            with self.subTest(gate="vartime_per_type", arch=arch):
                self.assertIn("contract (a0: []vartime u8, a1: vartime u64 in 0..8) -> vartime u64", res["canonical_acc"])
                # Canonical idempotence
                self.assertEqual(ode_canon.canonicalize(res["canonical_acc"])["canonical"], res["canonical_acc"])

        # 2. Disjointness: `f(a, mut a)` rejected; `f(a[0], mut a)` accepted (scalar element is pre-evaluated).
        src_disj_ok = '''
fn put0(v: u8, mut dst: [4]u8)
    ensures dst == old(dst) with [0: v]
    stack(0)
{
    dst[0] := v
}
extern "C" fn top_ok(mut a: [4]u8)
    ensures a == old(a) with [0: old(a)[1]]
    stack(64)
{
    put0(a[1], mut a)
}
'''
        _pack_both(src_disj_ok, "top_ok")

        src_disj_bad = '''
fn copy_ro(src: [4]u8, mut dst: [4]u8)
    requires disjoint(src, dst, 1)
    ensures dst == old(dst) with [0: src[0]]
    stack(0)
{
    dst[0] := src[0]
}
extern "C" fn top_bad(mut a: [4]u8)
    ensures a == old(a)
    stack(64)
{
    copy_ro(a, mut a)
}
'''
        with self.assertRaisesRegex(ode_unified.UnifiedErr, "aliasing"):
            ode_unified.parse_unified(src_disj_bad, src="disj_bad.ode")

        # 3. Directional `vartime` (`fill(out vt_buf)` rejected) & nominal `record` fields inside `vartime fn`.
        neg_mode = [
            (
                "out_contravariant",
                '''
fn fill_ko(out dst: [4]u8, k: u8)
    ensures dst == [k for i in 0..4]
    stack(0)
{
    for i in 0..4 invariant dst[0..i] == [k for j in 0..i] { dst[i] := k }
}
fn caller(k: u8) -> u64 ensures result == 0 stack(64) {
    var vt_buf: [4]vartime u8
    fill_ko(out vt_buf, k)
    return 0
}
''',
                "vartime` destination to `out` parameter",
            ),
            (
                "nominal_record_ko_field_in_vartime_rec",
                '''
record Pair { len: vartime u64, key: [4]u8 }
fn bad_rec(r: Pair) -> vartime u64
    ensures result == 0
    stack(0)
{
    if r.key[0] == 1 { return 0 }
    return 0
}
''',
                "kept out of the trace",
            ),
            (
                "vartime_record_type_rejected",
                '''
record Pair { a: u64 }
fn bad(r: vartime Pair) -> u64 ensures result == 0 stack(0) { return 0 }
''',
                "mark scalar/element fields inside `record Pair`",
            ),
            (
                "bound_dotted_hint",
                'fn f(x: u64 in 0..s.MAX) -> u64 ensures result == x stack(0) { return x }',
                "(s.MAX)",
            ),
            (
                "spec_fn_vartime_rejected",
                'spec fn g(x: vartime u64) -> nat { x }',
                "spec fn",
            ),
            (
                "reserved_out_param",
                'fn f(out: u64) -> u64 ensures result == out stack(0) { return out }',
                "reserved",
            ),
            (
                "legacy_amp",
                'fn f(a: &[u8]) -> u64 ensures result == 0 stack(0) { return 0 }',
                "&",
            ),
            (
                "legacy_array",
                'fn f(a: [u8; 4]) -> u64 ensures result == 0 stack(0) { return 0 }',
                "[N]T",
            ),
            (
                "legacy_angle_bound",
                'fn f(x: u64<0..4>) -> u64 ensures result == x stack(0) { return x }',
                "u64 in lo..hi",
            ),
            (
                "legacy_trace",
                'fn f(x: trace u64) -> u64 ensures result == x stack(0) { return x }',
                "vartime",
            ),
            (
                "legacy_struct",
                'struct S { a: u64 }',
                "record",
            ),
            (
                "legacy_match",
                'fn f(x: vartime u64) -> u64 ensures result == 0 stack(0) { match x { 0 => { return 0 }, _ => { return 0 } } }',
                "case",
            ),
            (
                "explicit_in_call_arg",
                'fn g(a: [4]u8) -> u64 ensures result == 0 stack(0) { return 0 }\nfn f(a: [4]u8) -> u64 ensures result == 0 stack(64) { return g(in a) }',
                "unmarked",
            ),
            (
                "removed_vartime_fn",
                'vartime fn f(x: u64) -> u64 ensures result == x stack(0) { return x }',
                "removed",
            ),
        ]
        for label, bad_src, want in neg_mode:
            with self.subTest(neg_mode=label):
                with self.assertRaises((ode2_parse.Ode2ParseErr, ode2_type.Ode2TypeErr, ode_unified.UnifiedErr)) as cm:
                    ode_unified.parse_unified(bad_src, src=f"neg_{label}.ode")
                self.assertIn(want, str(cm.exception))

        # 4. Nominal all-`vartime` record (including a field literally named `len`).
        src_rec_ok = '''
record AllVt { len: vartime u64 in 0..5, tag: vartime u64 }
extern "C" fn ok_rec(r: AllVt) -> vartime u64
    ensures result == if r.len == 2 { 1 } else { 0 }
    stack(0)
{
    if r.len == 2 { return 1 }
    return 0
}
'''
        _pack_both(src_rec_ok, "ok_rec")

        import subprocess
        # 5. Lean `ExecRead.lean` and Rust `exec_read.rs` BOTH reject legacy `.acc` syntax (`&`, `[u8; N]`, `trace`).
        with tempfile.TemporaryDirectory() as td:
            for tag, bad_acc in (
                ("legacy_amp", b"spec fn f0(a0: &[u8]) -> [1]u8 { [0 for v0 in 0..1] }\nexecutable { requires stdin.len <= 1\n ensures stdout == f0(stdin)\n stack(0) }\n"),
                ("legacy_arr", b"spec fn f0(a0: []u8) -> [u8; 1] { [0 for v0 in 0..1] }\nexecutable { requires stdin.len <= 1\n ensures stdout == f0(stdin)\n stack(0) }\n"),
                ("legacy_trace", b"spec fn f0(a0: []trace u8) -> [1]u8 { [0 for v0 in 0..1] }\nexecutable { requires stdin.len <= 1\n ensures stdout == f0(stdin)\n stack(0) }\n"),
            ):
                with self.subTest(exec_read_neg=tag):
                    acc = Path(td) / "legacy.acc"
                    acc.write_bytes(bad_acc)
                    for exe in (ode_audit._find_lean(), *ode_audit._find_rust()):
                        r = subprocess.run([exe, "--read", acc], capture_output=True, text=True)
                        self.assertEqual((r.returncode, r.stdout[:9]), (1, "refused: "), (tag, exe, r))

    def test_43_bool_lit_mixed_with_prop_in_spec_choice(self):
        src = """
spec fn step_ok(a: [16]u8, sh2: nat, ss: nat, lo0: nat, hi0: nat) -> [16]u8 {
    let ok0 = if sh2 != 0 { false }
              else if ss == 0 { lo0 <= hi0 && hi0 < 100 }
              else { lo0 <= hi0 && lo0 >= 5 }
    if ok0 && true { a with [0: 1] } else { a }
}

extern "C" fn apply_ok(
    mut a: [16]vartime u8,
    sh2: vartime u64,
    ss: vartime u64,
    lo0: vartime u64,
    hi0: vartime u64,
)
    ensures a == step_ok(old(a), sh2, ss, lo0, hi0)
    stack(0)
{
    if sh2 == 0 {
        if ss == 0 {
            if lo0 <= hi0 && hi0 < 100 { a[0] := 1 }
        } else {
            if lo0 <= hi0 && lo0 >= 5 { a[0] := 1 }
        }
    }
}
"""
        _pack_both(src, "apply_ok", check_same_id=True)

    def test_44_explicit_export_stack_needs_and_target_qualified_needs(self):
        # 1. `extern "C" fn` without `stack(...)` is refused; private `fn` still infers it.
        no_stack = 'extern "C" fn id_fn(x: u64) -> u64 ensures result == x { return x }\n'
        with self.assertRaisesRegex(ode_unified.UnifiedErr, r'must declare explicit `stack'):
            ode_unified.parse_unified(no_stack, target="x86_64")
        priv = no_stack.replace('extern "C" ', '')
        p_priv = ode_unified.parse_unified(priv, target="x86_64")
        self.assertIsNone(p_priv["fns"][0]["impls"]["x86_64"].get("hl_err"))

        # 2. Target-qualified `needs(x86_64: avx)` emits `needs(avx)` on x86_64 and none on arm64.
        vec_src = '''spec fn id4(s: [4]u32) -> [4]u32 { [s[0], s[1], s[2], s[3]] }
extern "C" fn copy4(out dst: [4]u32, src: [4]u32)
    ensures dst == id4(src)
    needs(x86_64: avx)
    stack(0)
{
    dst.u32x4(0) := src.u32x4(0)
}
'''
        x86_acc = ode_canon.canonicalize_ode(vec_src, fn_name="copy4", target="x86_64")["canonical"]
        arm_acc = ode_canon.canonicalize_ode(vec_src, fn_name="copy4", target="arm64")["canonical"]
        self.assertIn("needs(avx)", x86_acc)
        self.assertNotIn("needs(", arm_acc)

        # 3. Omitting `needs(avx)` on x86_64 export is refused; standalone `.acc` refuses `needs(x86_64: ...)`.
        with self.assertRaisesRegex(ode_unified.UnifiedErr, r'needs\(avx\)'):
            ode_canon.canonicalize_ode(vec_src.replace("    needs(x86_64: avx)\n", ""), fn_name="copy4", target="x86_64")
        with self.assertRaisesRegex(ode2_parse.Ode2ParseErr, r'target-qualified `needs\(x86_64:'):
            ode2_parse.parse_acc("contract () { needs(x86_64: avx) stack(0) }")

        # 4. Packing a private `fn` is refused (`extern "C" fn` is the one export rule).
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "priv.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(priv)
            with self.assertRaisesRegex(ValueError, r'cannot pack private `fn id_fn`'):
                ode_audit.pack_verified(p, os.path.join(td, "priv.o"), fn_name="id_fn", target="x86_64", verifier="both")

    def test_sibling_whole_array_invariant_substitution(self):
        """A whole-array invariant `h == rhs` may be referenced by sibling scalar and array clauses."""
        src = """spec fn zeros4() -> [4]u8 { [0 for j in 0..4] }
spec fn step4(h: [4]u8, b: u8) -> [4]u8 {
    let idx = u64(b) & 3
    h with [idx: u8((u64(h[idx]) + 1) & 255)]
}
spec fn hist4(a: [8]u8, n: nat) -> [4]u8 decreases n {
    if n == 0 { zeros4() } else { step4(hist4(a, n - 1), a[n - 1]) }
}
spec fn sum_prefix(h: [4]u8, k: nat) -> u32 decreases k {
    if k == 0 { 0 } else { sum_prefix(h, k - 1) +% u32(h[k - 1]) }
}
extern "C" fn prefix_total(out dst: [4]u32, a: [8]vartime u8) -> vartime u32
    ensures result == sum_prefix(hist4(a, 8), 4),
            dst == [u32(hist4(a, 8)[j]) for j in 0..4]
    stack(128)
{
    var h: [4]vartime u8
    for i in 0..4 invariant h[0..i] == zeros4()[0..i] { h[i] := 0 }
    for i in 0..8 invariant h == hist4(a, i) {
        let idx = u64(a[i]) & 3
        h[idx] := u8((u64(h[idx]) + 1) & 255)
    }
    var acc: vartime u32 := 0
    for i in 0..4
        invariant h == hist4(a, 8),
                  acc == sum_prefix(h, i),
                  dst[0..i] == [u32(h[j]) for j in 0..4][0..i]
    {
        let c = u32(h[i])
        dst[i] := c
        acc := acc +% c
    }
    return acc
}
"""
        _pack_both(src, "prefix_total", check_same_id=True)
        # Without `h == hist4(a, 8)`, naming local buffer `h` whole in a scalar invariant is still refused.
        bad = src.replace("        invariant h == hist4(a, 8),\n", "        invariant ")
        with self.assertRaisesRegex(ode_unified.UnifiedErr, r"is named by its elements at numbers"):
            ode_unified.parse_unified(bad, src="bad_sibling.ode", target="x86_64")

    def test_what_is_worked_out_before_a_loop_is_so_after_it(self):
        """The front end says at a loop what each name before it is. Of a number that is shifted to the left, what goes over the top is gone."""
        source = """extern "C" fn over(x: u64, y: u64 in 0..1000, n: vartime u64) -> u64
    ensures result == SAYS
    stack(0)
{
    let t: u64 = CODE
    var k: u64 := 0
    for i in 0..n invariant k == 0 { k := k & 1 }
    return t
}
"""
        for code, says, wrong in (("x << 61", "u64(x << 61)", "u64(x << 60)"), ("x << 3", "u64(x << 3)", "8 * x"), ("(x << 3) >> 3", "x % 2305843009213693952", "x"),
                                  ("y << 3", "8 * y", "8 * y + 8"), ("x *% 8", "u64(x << 3)", "8 * x"), ("(x << 7) & 1023", "u64(x << 7) % 1024", "x % 1024")):
            text = source.replace("CODE", code)
            with self.subTest(code): _pack_both(text.replace("SAYS", says), "over")
            for arch in ("x86_64", "arm64"):
                with self.subTest(code, says=wrong, arch=arch), tempfile.TemporaryDirectory() as td:
                    path = Path(td, "over.ode")
                    path.write_text(text.replace("SAYS", wrong), encoding="utf-8")
                    with self.assertRaises(ode_audit.PackProofError):
                        ode_audit.pack_verified(str(path), str(Path(td, "over.o")), fn_name="over", target=arch, verifier="both")


if __name__ == "__main__":
    unittest.main()
