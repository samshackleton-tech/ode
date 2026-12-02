#!/usr/bin/env pypy3
"""Causal tests for the 4 v16 RCA UX improvements:
  1. Source-level loop/call obligation diagnostics (entry vs back-edge vs return,
     call-site stack budget, runtime-loop frame generalization, step-cap inconclusiveness).
  2. Unified storage-constraint diagnostics (call-live callees, proof-clause register
     requirement, safe stack-var candidates, remaining stack budget & frame breakdown).
  3. Lane-by-lane SIMD oracle / shuffle debugger (`refute_conc` transpose/permutation/
     duplicate detection + `ode advise --lanes` on both x86-64 and AArch64 + zero
     Quickstart leakage).
  4. Partial-source truncation detection & granular failure categories in `run_suite.py`.
"""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for _d in (str(HERE), str(ROOT / "proof-core"), str(ROOT / "core"),
           str(ROOT / "kcheck"), str(ROOT / "advice"), str(ROOT / "paper" / "EXPERIMENTS")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import ode_audit
import ode_tool
import ode_unified
import prove
import refute_conc
import run_suite

HAVE_LEAN = os.path.isfile(prove.EXE)
STD_STORES = (str(ROOT / "std"),)


def _pack_expect_fail(src, fn_name, target):
    with tempfile.TemporaryDirectory(prefix="ode_ux_") as td:
        d = Path(td)
        sp = d / "t.ode"
        sp.write_text(src, encoding="utf-8")
        try:
            res = ode_audit.pack_verified(
                str(sp), None, str(d / "o.o"), str(d / "o.proof"),
                fn_name=fn_name, target=target, c_abi=True, stores=STD_STORES,
            )
            raise AssertionError(f"Expected failure, got verdict={res['verdict']}")
        except (ode_audit.PackProofError, ode_unified.UnifiedErr) as exc:
            if isinstance(exc, ode_audit.PackProofError):
                by_sym = {exc.fn_sym: exc.info} if (exc.fn_sym and exc.info) else {}
                diag, _ = ode_tool.format_source_diagnostic(
                    by_sym, exc.pc, exc.fn_sym, exc.reason, target=exc.target,
                    contract=exc.contract, spec_text=exc.spec_text,
                )
                if exc.extra_note:
                    diag = diag + "\n" + exc.extra_note
                return diag
            return str(exc)


class TestUXDiagnostics(unittest.TestCase):
    # ---- UX #1: Source-level loop & call obligation diagnostics ----

    @unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify/odeprove")
    def test_01_loop_backedge_vs_return_missing_progress(self):
        # A. Back-edge failure from global cap instead of inductive `acc <= 255 * i` (F26 pattern)
        src_cap = """\
def sum_b(a, n) {
    if n == 0 then 0 else sum_b(a, n - 1) + a[n - 1]
}
fn sum_cap(a: n bytes, n: u64) -> u64
    requires n <= 16
    returns sum_b(a, n)
    trace depends on n
{
    var i: u64 := 0
    var acc: u64 := 0
    while i < n
        maintains i <= n, acc <= 4080
        maintains sum_b(a, i) == acc
        decreases n - i
    {
        acc := acc + a[i]
        i := i + 1
    }
    return acc
}
"""
        diag_cap = _pack_expect_fail(src_cap, "sum_cap", "arm64")
        self.assertIn("obligation site: loop back-edge", diag_cap)
        self.assertIn("acc <= 4080", diag_cap)
        self.assertIn("inductive bound", diag_cap)

        # Positive control: replacing fixed cap with inductive `acc <= 255 * i` proves `shown`!
        src_ind = src_cap.replace("acc <= 4080", "acc <= 255 * i")
        with tempfile.TemporaryDirectory(prefix="ode_ux_ok_") as td:
            d = Path(td)
            sp = d / "ok.ode"
            sp.write_text(src_ind, encoding="utf-8")
            res = ode_audit.pack_verified(
                str(sp), None, str(d / "o.o"), str(d / "o.proof"),
                fn_name="sum_cap", target="arm64", c_abi=True, verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")

        # A0. Entry failure: functionally correct code with a `maintains` clause false on entry (`i + 1 <= n` fails at n == 0!)
        src_entry_bad = src_cap.replace("maintains i <= n, acc <= 4080", "maintains i + 1 <= n, acc <= 255 * i")
        diag_ent = _pack_expect_fail(src_entry_bad, "sum_cap", "arm64")
        self.assertIn("obligation site: loop entry", diag_ent)
        self.assertNotIn("obligation site: loop back-edge", diag_ent)

        # B. Return failure from missing progress relation in loop `maintains` (F16/F18/F32 pattern)
        src_noprog = """\
def sum_b(a, n) {
    if n == 0 then 0 else sum_b(a, n - 1) + a[n - 1]
}
fn sum_noprog(a: n bytes, n: u64) -> u64
    requires n <= 16
    returns sum_b(a, n)
    trace depends on n
{
    var i: u64 := 0
    var acc: u64 := 0
    while i < n
        maintains i <= n, acc <= 255 * i
        decreases n - i
    {
        acc := acc + a[i]
        i := i + 1
    }
    return acc
}
"""
        diag_ret = _pack_expect_fail(src_noprog, "sum_noprog", "x86_64")
        self.assertIn("obligation site: function return", diag_ret)
        self.assertIn("missing progress relation", diag_ret)

    @unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify/odeprove")
    def test_02_runtime_loop_vector_buf_vs_straight_line_hint(self):
        # Pre-loop vector `buf` reloaded inside a runtime (non-unrolled) loop (F03 pattern):
        # hint MUST explain loop frame generalization + `unroll`, NOT scalar-vs-vector.
        src_loop_buf = """\
def add7(w) { [w[i] + w[i] + w[i] + w[i] + w[i] + w[i] + w[i] for i in 0..4] }
fn vec_loop_buf(out: 16 bytes, inp: 16 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(add7(words(inp)))
    trace depends on nothing
    stack 64
{
    buf tmp[16] align 16
    let v0: u32x4 := inp.u32x4(0)
    tmp.u32x4(0) := v0
    var acc: u32x4 := v0
    for r in 0..6 {
        let cur: u32x4 := tmp.u32x4(0)
        acc +%= cur
    }
    out.u32x4(0) := acc
}
"""
        diag_lb = _pack_expect_fail(src_loop_buf, "vec_loop_buf", "x86_64")
        self.assertIn("forgotten when the loop header generalizes", diag_lb)
        self.assertIn("unroll", diag_lb)

        # Positive control: adding `unroll` makes the exact same loop verify `shown` on both verifiers!
        src_unrolled = src_loop_buf.replace("for r in 0..6 {", "for r in 0..6 unroll {")
        with tempfile.TemporaryDirectory(prefix="ode_ux_vok_") as td:
            d = Path(td)
            sp = d / "u.ode"
            sp.write_text(src_unrolled, encoding="utf-8")
            res = ode_audit.pack_verified(
                str(sp), None, str(d / "o.o"), str(d / "o.proof"),
                fn_name="vec_loop_buf", target="x86_64", c_abi=True, verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")

    @unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify/odeprove")
    def test_03_call_site_stack_exhaustion_diagnostic(self):
        # Recursive call whose stack formula `32 + 32 * d` is exhausted when `d` is unchanged (F15 pattern)
        src_stk_call = """\
def id_n(d, k) { if k == 0 then d else id_n(d, k - 1) }
fn rec_sib(d: u64, k: u64) -> u64
    requires d <= 4, k <= 4
    returns id_n(d, k)
    decreases k
    trace depends on d, k
    stack 32 + 32 * d
{
    if k == 0 { return d }
    let r: u64 := rec_sib(d, k - 1)
    return r
}
"""
        for arch in ("arm64", "x86_64"):
            diag_sc = _pack_expect_fail(src_stk_call, "rec_sib", arch)
            self.assertIn("stack", diag_sc.lower(), arch)
            self.assertIn("obligation site: call to `rec_sib`", diag_sc, arch)       # the function's name on both targets
            self.assertIn("stack budget exhausted", diag_sc, arch)
        # an arithmetic fact that fails at an instruction that is no call: nothing is said of a call
        src_add = """\
fn add_two(a: u64, b: u64) -> u64
    returns a + b
    trace depends on a, b
{
    return a + b
}
"""
        for arch in ("arm64", "x86_64"):
            diag_add = _pack_expect_fail(src_add, "add_two", arch)
            self.assertIn("need entail", diag_add, arch)
            self.assertNotIn("obligation site: call to", diag_add, arch)

    def test_04_concrete_step_cap_is_inconclusive_never_false(self):
        # A valid terminating O(n^2) loop hitting a small max_steps cap MUST return `inconclusive`,
        # NEVER `FALSE` (`refused with a proof`, F31 regression).
        src = """\
fn slow_ok(n: u64) -> u64
    requires n == 20
    returns n
    trace depends on n
{
    var i: u64 := 0
    while i < n
        maintains i <= n
        decreases n - i
    {
        i := i + 1
    }
    return i
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_stepcap_") as td:
            sp = Path(td) / "s.ode"
            sp.write_text(src, encoding="utf-8")
            target, compiled = ode_tool.compile_source(str(sp), target="x86_64")
            parsed = ode_unified.parse_unified(src, str(sp))
            spec_txt, _ = ode_unified.extract_spec(parsed, target_key="x86_64", fn_name="slow_ok", src=str(sp))
            op = Path(td) / "s.o"
            op.write_bytes(compiled[0]["elf"])
            import estimate
            _, dec = estimate.decode_object(str(op), compiled[0]["symbol"], "x86_64")
            ref = refute_conc.refute_function({compiled[0]["symbol"]: dec}, compiled[0]["symbol"], spec_txt, "x86_64", cases=2, max_steps=15)
            self.assertEqual(ref["status"], "inconclusive", ref)
            self.assertNotEqual(ref["status"], "FALSE")
            self.assertIn("inconclusive", refute_conc.format_refutation(ref, "slow_ok"))

    # ---- UX #2: Unified storage-constraint diagnostics ----

    def test_05_unified_storage_constraints_reg_proof_and_stack_budget(self):
        # A. Live-across-call register exhaustion with proof-clause var, safe var, and tight stack budget (F06/F37/F39)
        src_tight = """\
fn leaf(x: u64) -> u64
    requires x <= 100
    returns x + 1
    trace depends on x
{
    var a := x + 1
    var b := a + 1
    var c := b + 1
    var d := c + 1
    var e := d + 1
    var f := e + 1
    return x + 1 + (a - a) + (b - b) + (c - c) + (d - d) + (e - e) + (f - f)
}
fn tight_caller(n: u64, x: u64) -> u64
    requires n <= 4, x <= 10
    returns x
    trace depends on n, x
    stack 48
{
    var a1 := x + 1
    var a2 := x + 2
    var a3 := x + 3
    var a4 := x + 4
    var a5 := x + 5
    var a6 := x + 6
    var i := 0
    while i < n
        maintains i <= n, a1 == x + 1
        decreases n - i
    {
        let t := leaf(i)
        i := i + 1
        let _u := t
    }
    return x + (a1 - a1) + (a2 - a2) + (a3 - a3) + (a4 - a4) + (a5 - a5) + (a6 - a6)
}
"""
        diag = _pack_expect_fail(src_tight, "tight_caller", "x86_64")
        self.assertIn("call-live constraint:", diag)
        self.assertIn("leaf", diag)
        self.assertIn("in proof clause", diag)
        self.assertIn("safe for stack var", diag)
        self.assertIn("stack budget", diag)
        self.assertIn("do NOT add another `stack var`", diag)

        # B. Scalar `stack var` named in `maintains` now verifies `shown` (Wirthy unification),
        #    while a vector `stack var` named in scalar `maintains` still lists safe alternatives.
        src_stk_maint = """\
fn ok_stk_maint(n: u64, x: u64) -> u64
    requires n <= 4, x <= 10
    returns n
    trace depends on n, x
    stack 64
{
    let cold_v := x + 5
    stack var i: u64 := 0
    while i < n
        maintains i <= n
        decreases n - i
    {
        i := i + 1
    }
    return i + (cold_v - cold_v)
}
"""
        with tempfile.TemporaryDirectory() as td:
            sp = os.path.join(td, "ok_sm.ode")
            with open(sp, "w") as f:
                f.write(src_stk_maint)
            res = ode_audit.pack_verified(sp, out_obj=os.path.join(td, "o.o"), out_proof=os.path.join(td, "o.proof"),
                                          fn_name="ok_stk_maint", target="x86_64", verifier="both")
            self.assertEqual(res["verdict"], "shown", f"ok_stk_maint: {res}")

        src_vstk_maint = """\
fn bad_vstk_maint(buf: 16 bytes, x: u64) -> u64
    requires x <= 10
    returns x
    trace depends on x
    stack 64
{
    let cold_v := x + 5
    stack var v: u32x4 := load_u32x4(buf, 0)
    join maintains v == 0
    return x + (cold_v - cold_v)
}
"""
        diag_sm = _pack_expect_fail(src_vstk_maint, "bad_vstk_maint", "x86_64")
        self.assertIn("vector `stack var v: u32x4` cannot be named directly in scalar", diag_sm)

        # B2. A variable the loop writes and a clause names is tagged `mutated in loop` and
        #     `safe for stack var`; doing what the tag says (three of them moved to the stack, across
        #     a loop with a call in it) is `shown` on both targets.
        tight_j = lambda decls: """\
fn leaf(x: u64) -> u64
    requires x <= 100
    returns x + 1
    trace depends on x
{
    var a := x + 1
    var b := a + 1
    var c := b + 1
    var d := c + 1
    var e := d + 1
    var f := e + 1
    return x + 1 + (a - a) + (b - b) + (c - c) + (d - d) + (e - e) + (f - f)
}
fn tight_j(n: u64, x: u64) -> u64
    requires n <= 4, x <= 10
    returns x
    trace depends on n, x
    stack 160
{
""" + decls + """\
    var a2 := x + 2
    var a3 := x + 3
    var a4 := x + 4
    var a5 := x + 5
    while i < n
        maintains i <= n, a1 == x + 1, j <= 4
        decreases n - i
    {
        let t := leaf(i)
        i := i + 1
        j := select(j < 4, j + 1, j)
        let _u := t
    }
    return x + (a1 - a1) + (a2 - a2) + (a3 - a3) + (a4 - a4) + (a5 - a5) + (j - j)
}
"""
        diag_j = _pack_expect_fail(tight_j("    var j := 0\n    var i := 0\n    var a1 := x + 1\n"), "tight_j", "x86_64")
        for v in ("i", "j"):
            self.assertRegex(diag_j, rf"(?m)^\s+{v} = r\d+ \[across call: leaf; in proof clause; mutated in loop; safe for stack var\]$")
        on_stack = tight_j("    stack(x86_64) var j: u64 := 0\n    stack(x86_64) var i: u64 := 0\n    stack(x86_64) var a1: u64 := x + 1\n")
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "tj.ode")
                with open(sp, "w") as f:
                    f.write(on_stack)
                res = ode_audit.pack_verified(sp, None, os.path.join(td, "o.o"), os.path.join(td, "o.proof"),
                                              fn_name="tight_j", target=arch, c_abi=True, verifier="both")
                self.assertEqual(res["verdict"], "shown", f"tight_j on the stack/{arch}: {res}")

        # C. Explicit stack budget exceeded reports exact per-component breakdown (F06)
        src_over_stk = """\
fn over_stk(x: u64) -> u64
    returns x
    trace depends on x
    stack 16
{
    buf tmp[32] align 16
    tmp.u64(0) := x
    return tmp.u64(0)
}
"""
        diag_os = _pack_expect_fail(src_over_stk, "over_stk", "x86_64")
        self.assertIn("exceeding explicit `stack 16`", diag_os)
        self.assertIn("breakdown:", diag_os)
        self.assertIn("local bufs 32 B", diag_os)

    # ---- UX #3: Lane-by-lane SIMD oracle / shuffle debugger & Quickstart leakage ----

    def test_06_simd_word_mismatch_transpose_and_duplicate_diagnosis(self):
        # 4x4 transpose diagnosis (F09 pattern)
        want16 = list(range(100, 116))
        got_t16 = [want16[4 * c + r] for r in range(4) for c in range(4)]
        d_t = "\n".join(refute_conc._diagnose_word_mismatch(want16, got_t16))
        self.assertIn("4x4 transpose", d_t)

        # 4-way 8-word lane-interleaved transpose (missing final transpose)
        want32 = [1000 + i for i in range(32)]
        got_inter = [want32[8 * l + w] for w in range(8) for l in range(4)]
        d_i = "\n".join(refute_conc._diagnose_word_mismatch(want32, got_inter))
        self.assertIn("lane-interleaved", d_i)
        self.assertIn("blocks:", d_i)

        # Duplicate output words diagnosis (F05 reused schedule word pattern)
        got_dup = list(want16)
        got_dup[5] = got_dup[2]
        d_d = "\n".join(refute_conc._diagnose_word_mismatch(want16, got_dup))
        self.assertIn("duplicate output words", d_d)

    def test_07_advise_lanes_both_targets_and_zero_quickstart_leakage(self):
        src_vec = """\
def mix4(a, b) { [a[0] + b[0], a[2] + b[2], a[1] + b[1], a[3] + b[3]] }
fn lane_demo(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, 1), disjoint(out, b, 1)
    ensures out = bytes_of(mix4(words(a), words(b)))
    trace depends on nothing
{
    let va: u32x4 := a.u32x4(0)
    let vb: u32x4 := b.u32x4(0)
    let lo: u32x4 := unpacklo32(va, vb)
    let hi: u32x4 := unpackhi32(va, vb)
    let c0: u32x4 := uzp1_32(lo, hi)
    let c1: u32x4 := uzp2_32(lo, hi)
    out.u32x4(0) := c0 +% c1
}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory(prefix=f"ode_lanes_{arch}_") as td:
                sp = Path(td) / "demo.ode"
                sp.write_text(src_vec, encoding="utf-8")
                res = ode_tool.run_advise(str(sp), fn_name="lane_demo", target=arch, show_lanes=True)
                lt = res["lanes_text"]
                self.assertIn("SIMD lane trace", lt)
                self.assertIn("a[0]", lt)
                self.assertIn("b[0]", lt)
                self.assertIn("counterexample", lt)

        # Zero benchmark-task leakage across all 10 active benchmark tasks after updating docs/QUICKSTART.md
        tasks_dir = ROOT / "paper" / "EXPERIMENTS" / "tasks"
        active = (
            "blake3_compress1", "blake3_compress_4way", "chacha20_4way",
            "ct_base64_decode", "der_valid", "ebpf", "ipv4_valid",
            "sha256_4way", "verifier_arm64_decode", "verifier_farkas_arena",
        )
        tasks = [json.loads((tasks_dir / f"{nm}.json").read_text(encoding="utf-8")) for nm in active]
        run_suite.check_quickstart_leakage(tasks)

    # ---- UX #4: Partial-source truncation & failure classification ----

    def test_08_partial_source_truncation_and_failure_categories(self):
        # Mid-file cut-off (F27 pattern: entry present, unclosed fence/brace, finish_reason == length)
        partial_reply = "```ode\nfn sha256_4way(out: 128 bytes) {\n    ldr q4, [x2, 32"
        src_p = run_suite.extract_ode_source(partial_reply, "sha256_4way")
        self.assertTrue(run_suite.is_partial_ode_truncation(partial_reply, src_p, "length"))
        # Negative control: same text with finish_reason == "stop" is a syntax error, NOT length truncation
        self.assertFalse(run_suite.is_partial_ode_truncation(partial_reply, src_p, "stop"))
        # Negative control: complete balanced file with finish_reason == "length" (e.g. trailing prose cut) is NOT partial
        complete_reply = "```ode\nfn sha256_4way(out: 128 bytes) {\n    return\n}\n```\nSome trailing prose cut"
        src_c = run_suite.extract_ode_source(complete_reply, "sha256_4way")
        self.assertFalse(run_suite.is_partial_ode_truncation(complete_reply, src_c, "length"))

        # Granular failure categories separate counterexample, reg alloc, stack budget, word rules
        self.assertEqual(run_suite.classify_failure("pack", "refused with a proof in foo: output disagrees", 1), "concrete_counterexample")
        self.assertEqual(run_suite.classify_failure("pack", "foo.ode: line 9: `let r: u64` has no free register", 1), "reg_alloc_no_free_reg")
        self.assertEqual(run_suite.classify_failure("pack", "lowered stack usage is 264 bytes, exceeding explicit `stack 256`", 1), "stack_budget_exceeded")
        self.assertEqual(run_suite.classify_failure("pack", "bytes of the frame that are not known words", 1), "word_vector_rule")
        self.assertEqual(run_suite.classify_failure("pack", "statement: the contract of h2 has a `requires` the verifier in Lean does not read yet", 1), "unsupported_spec_or_hl")

        # Non-linear/disjunctive `requires` hint (F20 / `%` precondition)
        src_bad_req = """\
fn bad_req(x: u64) -> u64
    requires x == 1 || x == 2
    returns x
    trace depends on x
{
    return x
}
"""
        diag_br = _pack_expect_fail(src_bad_req, "bad_req", "x86_64")
        self.assertIn("aligned(x, A)", diag_br)
        self.assertIn("||", diag_br)

    def test_09_v17_diagnostic_refinements(self):
        # 1. Early return inside a loop must be reported as "early return inside ... loop", NOT "after loop"
        src_early = """\
def ok_from(b, n, i) {
    if i >= n then 1
    else if b[i] == 0 then 0
    else ok_from(b, n, i + 1)
}
fn early_ret(b: n bytes, n: number) -> u64
    requires n <= 16
    returns ok_from(b, n, 0)
    trace depends on b, n
{
    for i in 0..n
    {
        if b[i] == 0 { return 0 }
    }
    return 1
}
"""
        diag_er = _pack_expect_fail(src_early, "early_ret", "x86_64")
        self.assertIn("early return inside", diag_er)
        self.assertNotIn("after loop at line", diag_er)

        # 2. Vector shift-XOR `(t << 12) ^ (t >> 20)` pinpoints `|` vs `^` on word-verifier refusal
        src_sxor = """\
def rot12(xs) { [xs[0] >>> 20, xs[1] >>> 20, xs[2] >>> 20, xs[3] >>> 20] }
fn bad_rot(out: 16 bytes, src: 16 bytes)
    requires disjoint(out, src, 1)
    ensures out = bytes_of(rot12(words(src)))
    trace depends on nothing
{
    let t: u32x4 := src.u32x4(0)
    out.u32x4(0) := (t << 12) ^ (t >> 20)
}
"""
        diag_sx = _pack_expect_fail(src_sxor, "bad_rot", "arm64")
        self.assertIn("shift-XOR", diag_sx)
        self.assertIn("replace `^` with `|`", diag_sx)

        # 3. Callee-saves-only `stack 0` excess explains callee-saved registers instead of stack vars/bufs
        src_cs = """\
fn too_many_for_stack0(a: number, b: number, c: number) -> u64
    requires a <= 10, b <= 10, c <= 10
    returns a + b + c
    trace depends on a, b, c
    stack 0
{
    let v1: u64 := a + 1
    let v2: u64 := b + 2
    let v3: u64 := c + 3
    let v4: u64 := v1 + 1
    let v5: u64 := v2 + 1
    let z: u64 := (v1 + v2 + v3 + v4 + v5) * 0
    return a + b + c + z
}
"""
        diag_cs = _pack_expect_fail(src_cs, "too_many_for_stack0", "x86_64")
        self.assertIn("callee-saves push", diag_cs)
        self.assertNotIn("reduce simultaneously live `stack var`s", diag_cs)

        # 4. Call-site stack refusal reports real HL local_stack (never falsely `0 B` when stack vars exist)
        src_cframe = """\
fn rec_f(d: number) -> u64
    requires d <= 8
    returns d
    trace depends on d
    decreases d
    stack 32
{
    if d == 0 { return 0 }
    stack var keep1: u64 := d
    stack var keep2: u64 := d + 1
    let r: u64 := rec_f(d - 1)
    return r + keep1 + keep2 - keep2 - d + 1
}
"""
        diag_cf = _pack_expect_fail(src_cframe, "rec_f", "x86_64")
        self.assertNotIn("local frame is 0 B", diag_cf)

        # 5. Nested-call temporary `__call_N` overflow mentions nested calls + stack var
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
        diag_nc = _pack_expect_fail(src_nc, "nested_spill", "x86_64")
        self.assertIn("nested-call temporary", diag_nc)

        # 6. Tightened classify_failure categories
        self.assertEqual(
            run_suite.classify_failure("pack", "refused: a use of a definition opened where a number is needed", 1),
            "spec_need_open",
        )
        self.assertEqual(
            run_suite.classify_failure("pack", "refused: a product of two unknowns: not here yet", 1),
            "unsupported_spec_or_hl",
        )
        self.assertEqual(
            run_suite.classify_failure("pack", "ode: foo.ode: every Ode function must have a contract", 2),
            "compile_or_parse_error",
        )

    def test_10_v18_vec_indexing_and_join_diagnostics(self):
        # 1. Indexing a `stack var` or register `u32x4`/`u32x16` variable must raise HLErr
        #    (never emit broken `vmovdqu [0], xmm*` or `str q*, [v*, 0]` assembly).
        src_stk_zmm = """\
def id16(xs) { [xs[0], xs[1], xs[2], xs[3]] }
fn bad_stk_zmm(out: 16 bytes, blocks: 64 bytes)
    requires disjoint(out, blocks, 1)
    ensures out = bytes_of(id16(words(blocks)))
    trace depends on nothing
    stack 128
for x86_64 needs avx needs avx512 {
    stack var zm0: u32x16 := blocks.u32x16(0)
    let b0: u32x4 := blocks.u32x4(0)
    zm0.u32x4(0) := b0
    out.u32x4(0) := b0
}
"""
        diag_zmm = _pack_expect_fail(src_stk_zmm, "bad_stk_zmm", "x86_64")
        self.assertIn("cannot index `u32x16` variable `zm0`", diag_zmm)
        self.assertIn("buf zm0: 64 bytes align 64", diag_zmm)
        self.assertNotIn("bad memory operand: [0]", diag_zmm)

        src_reg_vec = """\
def id4(xs) { [xs[0], xs[1], xs[2], xs[3]] }
fn bad_reg_vec(out: 16 bytes, src: 16 bytes)
    requires disjoint(out, src, 1)
    ensures out = bytes_of(id4(words(src)))
    trace depends on nothing
{
    var v: u32x4 := src.u32x4(0)
    v.u32x4(0) := src.u32x4(0)
    out.u32x4(0) := v
}
"""
        for arch in ("x86_64", "arm64"):
            diag_rv = _pack_expect_fail(src_reg_vec, "bad_reg_vec", arch)
            self.assertIn("cannot index `u32x4` variable `v`", diag_rv)

        src_stk_ptr = """\
fn bad_stk_ptr(src: 8 bytes) -> u64
    returns src[0]
    trace depends on src
    stack 32
{
    stack var p: u64 := src
    return p[0]
}
"""
        for arch in ("x86_64", "arm64"):
            diag_sp = _pack_expect_fail(src_stk_ptr, "bad_stk_ptr", arch)
            self.assertIn("cannot index `stack var` `p` directly as a pointer", diag_sp)

        # 2. A loop-local scalar `stack let` holding a loaded/masked value survives a `join`
        #    (`shown` by both verifiers on both arches; before frame slots at places this was
        #    refused with `a read of the frame where nothing was written`), while a vector
        #    `stack let` read after a `join` gets a hint that names the `join`.
        src_join_stk = """\
def cd(f, x) { if f == 0 then x else cd(f - 1, x) }
fn ok_join_stk(b: n bytes, n: number, fuel: number, x: number) -> u64
    requires n == 4, fuel <= 8, x <= 100
    returns cd(fuel, x)
    trace depends on b, n, fuel, x
    stack 64
{
    var f: u64 := fuel
    var r: u64 := x
    while f > 0
        maintains r <= 100, cd(fuel, x) == cd(f, r)
        decreases f
    {
        stack let d: u64 := b[0] & 15
        join maintains r <= 100, cd(fuel, x) == cd(f, r)
        if d == 1 { r := r }
        f := f - 1
    }
    return r
}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "js.ode")
                with open(sp, "w") as f:
                    f.write(src_join_stk)
                res = ode_audit.pack_verified(sp, out_obj=os.path.join(td, "o.o"), out_proof=os.path.join(td, "o.proof"),
                                              fn_name="ok_join_stk", target=arch, verifier="both")
                self.assertEqual(res["verdict"], "shown", f"ok_join_stk/{arch}: {res}")

        # A loop clause that names a `stack var` declared in the loop's body is refused with a hint
        # that says what to do; doing it (the declaration before the loop) is `shown`.
        src_body_local = """\
fn body_local_named(n: number) -> u64
    requires n <= 3
    returns n
    trace depends on n
    stack 64
{
    var i: u64 := 0
    while i < n
        maintains i <= n, q <= 5
        decreases n - i
    {
        stack var q: u64 := 5
        i := i + q - 4
    }
    return i
}
"""
        src_declared_before = src_body_local.replace(
            "    var i: u64 := 0\n", "    var i: u64 := 0\n    stack var q: u64 := 5\n").replace(
            "        stack var q: u64 := 5\n", "        q := 5\n")
        self.assertNotEqual(src_declared_before, src_body_local)
        for arch in ("x86_64", "arm64"):
            diag_bl = _pack_expect_fail(src_body_local, "body_local_named", arch)
            self.assertIn("have initialized stack slots", diag_bl)
            self.assertIn("names a `stack var` that is not written on every path before it", diag_bl)
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "db.ode")
                with open(sp, "w") as f:
                    f.write(src_declared_before)
                res = ode_audit.pack_verified(sp, out_obj=os.path.join(td, "o.o"), out_proof=os.path.join(td, "o.proof"),
                                              fn_name="body_local_named", target=arch, verifier="both")
                self.assertEqual(res["verdict"], "shown", f"declared before/{arch}: {res}")

        src_join_vec = """\
def cp4(w) { [w[i] for i in 0..4] }
fn bad_join_vec(out: 16 bytes, b: 16 bytes, x: number) -> u64
    requires disjoint(out, b, 1), x <= 100
    ensures out = bytes_of(cp4(words(b)))
    returns x
    trace depends on x
    stack 96
{
    stack let v: u32x4 := b.u32x4(0)
    var r: u64 := x
    if x == 1 { r := 1 } else { r := x }
    join maintains r == x
    out.u32x4(0) := v
    return r
}
"""
        for arch in ("x86_64", "arm64"):
            diag_jv = _pack_expect_fail(src_join_vec, "bad_join_vec", arch)
            self.assertIn("sixteen bytes of the frame that are not known words", diag_jv)
            self.assertIn("a vector `stack var`", diag_jv)
            self.assertIn("forgotten at the `join`", diag_jv)
            self.assertNotIn("requires 32-bit word writes", diag_jv)

        h_js = ode_tool._diagnostic_hint(
            "refused: a read of the frame where nothing was written", "x86_64",
            info={"hl_meta": {"loops": []}, "places": {"f": "place j {\n  keep rax\n}\n"}},
        )
        self.assertIn("must be written on every path that reaches the `join`", h_js)
        self.assertNotIn("`join` clears `stack var` slots", h_js)
        # (the same refusal of a function written in instructions, which has no `stack var`)
        h_raw = ode_tool._diagnostic_hint(
            "refused: a place must keep the stack pointer, name registers, and have initialized stack slots", "x86_64")
        self.assertIn("only stack slots that every path to it has written", h_raw)
        self.assertNotIn("stack var", h_raw)

        # 3. Unnecessary `join` after a helper call drops held call values: `_fn_has_join`
        #    distinguishes `join` from `while` loops and tailors the held-value hint
        src_with_join = """\
fn with_join(x: number) -> u64
    requires x <= 10
    returns x
    trace depends on x
{
    var i: u64 := x
    while i > 0
        maintains i <= 10
        decreases i
    {
        i := i - 1
    }
    join maintains x <= 10
    return x
}
"""
        src_while_only = """\
fn while_only(x: number) -> u64
    requires x <= 10
    returns x
    trace depends on x
{
    var i: u64 := x
    while i > 0
        maintains i <= 10
        decreases i
    {
        i := i - 1
    }
    return x
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_ux_jh_") as td:
            p1 = Path(td) / "wj.ode"
            p2 = Path(td) / "wo.ode"
            p1.write_text(src_with_join, encoding="utf-8")
            p2.write_text(src_while_only, encoding="utf-8")
            _, comp1 = ode_tool.compile_source(str(p1), target="arm64")
            _, comp2 = ode_tool.compile_source(str(p2), target="arm64")
            self.assertTrue(ode_tool._fn_has_join(comp1[0]))
            self.assertFalse(ode_tool._fn_has_join(comp2[0]))
            reason_held = "a number is expected (or a use of a definition whose value is held)"
            h_join = ode_tool._diagnostic_hint(reason_held, "arm64", info=comp1[0])
            h_plain = ode_tool._diagnostic_hint(reason_held, "arm64", info=comp2[0])
            self.assertIn("drops earlier held helper-call results", h_join)
            self.assertNotIn("drops earlier held helper-call results", h_plain)
            self.assertIn("whose `returns` matches that exact spec call", h_plain)

        # 4. Tightened classify_failure categories for empty-frame-slot & held-number refusals
        self.assertEqual(
            run_suite.classify_failure("pack", "refused: a read of the frame where nothing was written", 1),
            "place_error",
        )
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused: a number is expected (or a use of a definition whose value is held)",
                1,
            ),
            "spec_need_open",
        )

    def test_11_cold_param_stack_var_hint(self):
        """When x86-64 runs out of call-preserved registers and a live parameter is NOT
        named in any proof clause (like `n` in v18 `verifier_farkas_arena`), `_refuse_spill`
        must tag it `[cold param: copy to stack var to free reg]` and recommend copying it
        into `stack(x86_64) var saved_<p>: u64 := <p>` — never claiming no live variable
        can move to the stack."""
        src = """\
def sum_loop(a, b, c, t, lim) {
    if t >= lim then 0
    else (a[t] + b[t] + c) + sum_loop(a, b, c, t + 1, lim)
}

fn step_h(b: m bytes, m: number, a: n bytes, n: number, t: u64, c: u64, lim: u64) -> u64
    requires n <= 64, m <= 64, t < n, t < m, c <= 100, lim <= 64
    returns a[t] + b[t] + c
    trace depends on b, m, a, n, t, c, lim
{
    let x: u64 := a[t] + b[t]
    let y: u64 := c + (lim - lim)
    return x + y
}

fn loop_caller(a: n bytes, n: number, b: m bytes, m: number, c: u64, lim: u64) -> u64
    requires n == 16, m == 16, lim <= 16, c <= 100
    returns sum_loop(a, b, c, 0, lim)
    trace depends on a, n, b, m, c, lim
    stack 256
{
    var t: u64 := 0
    var acc: u64 := 0
    while t < lim
        maintains t <= lim, acc <= t * 620
        maintains acc + sum_loop(a, b, c, t, lim) == sum_loop(a, b, c, 0, lim)
        decreases lim - t
    {
        acc := acc + step_h(b, m, a, n, t, c, lim)
        t += 1
    }
    return acc
}
"""
        diag = _pack_expect_fail(src, "loop_caller", "x86_64")
        self.assertIn("cold param: copy to stack var to free reg", diag)
        self.assertIn("stack(x86_64) var saved_", diag)
        self.assertNotIn("none of the live locals above can safely become", diag)

    def test_12_local_wrapper_def_hint_x86_leaves_and_entail(self):
        """`_local_wrapper_def_hint` must match x86-64 `CALL(...)` rows, contracts whose
        spec roots live in `leaves` (`ensures out = ...`), and `need entail` failures."""
        spec_text = (
            "def spec_a(x) { x + 1 }\n"
            "def spec_out(buf) { [ spec_a(buf[j]) for j in 0..4 ] }\n"
            "def wrapped_a(x) { spec_a(x) }\n"
        )
        contracts = {
            "pack_a": {"returns": ("call", "wrapped_a", [("name", "x")])},
        }
        # 1. x86-64 `call CALL(pack_a)` + `leaves`-only contract (no `returns`)
        contract_leaves = {
            "returns": None,
            "leaves": [{"name": "out", "expr": ("call", "spec_out", [("name", "buf")])}],
        }
        info_x86 = {
            "hl_meta": {"loops": [], "var_map": []},
            "line_map": [{"asm": "call CALL(pack_a)", "line": 12}],
        }
        h_x86 = ode_tool._diagnostic_hint(
            "need compare", "x86_64", info=info_x86, contract=contract_leaves,
            row={"asm": "cmp r12, 4", "line": 10}, contracts=contracts, spec_text=spec_text,
        )
        self.assertIsNotNone(h_x86)
        self.assertIn("wrapped_a", h_x86)
        self.assertIn("pack_a", h_x86)

        # 2. `need entail` failure at a loop back-edge (`cmp`, not `sub`/`add`/`call`)
        h_ent = ode_tool._diagnostic_hint(
            "need entail", "arm64", info=info_x86, contract=contract_leaves,
            row={"asm": "cmp x19, 64", "line": 10}, contracts=contracts, spec_text=spec_text,
        )
        self.assertIsNotNone(h_ent)
        self.assertIn("wrapped_a", h_ent)
        self.assertIn("pack_a", h_ent)

    def test_13_local_stack_buf_dynamic_and_named_hints(self):
        """Non-unrolled local stack `buf` indexing and naming a local `buf` in a proof
        clause must emit actionable `unroll` hints instead of returning None."""
        info_buf = {
            "hl_meta": {
                "loops": [{"line": 197, "end_line": 202}, {"line": 198, "end_line": 201}],
                "var_map": [("sbuf", "buf[128]", "[sp+1024]", "align 16"), ("wbuf", "buf[1024]", "[sp+0]", "align 16")],
            },
            "line_map": [],
        }
        # 1. Scalar dynamic read/write on local stack buf inside non-unrolled loop
        h_read = ode_tool._diagnostic_hint(
            "refused: a read that is neither of the frame nor of a run given",
            "arm64", info=info_buf, row={"asm": "ldr w10, [x13, 0]", "line": 199, "src": "let v: u64 := sbuf.u32(wi * 16 + blk * 4)"},
        )
        self.assertIsNotNone(h_read)
        self.assertIn("sbuf", h_read)
        self.assertIn("unroll", h_read)
        self.assertIn("197", h_read)

        # 2. Vector dynamic read on local stack buf inside non-unrolled loop
        h_vec = ode_tool._diagnostic_hint(
            "refused: sixteen bytes that are of no run of words given to read",
            "arm64", info=info_buf, row={"asm": "ldr q16, [x13, 0]", "line": 142, "src": "let wm2: u32x4 := wbuf.u32x4((i - 2) * 16)"},
        )
        self.assertIsNotNone(h_vec)
        self.assertIn("wbuf", h_vec)
        self.assertIn("unroll", h_vec)

        # 3. Local stack buf named in a loop maintains clause
        h_name = ode_tool._diagnostic_hint(
            "refused: the name wbuf stands for nothing here",
            "x86_64", info=info_buf, row={"asm": "cmp r9, 64", "line": 26, "src": "for t in 16..64"},
        )
        self.assertIsNotNone(h_name)
        self.assertIn("wbuf", h_name)
        self.assertIn("local stack `buf`", h_name)
        self.assertIn("unroll", h_name)

        # 4. Non-buf pointer walk still gets a helpful hint (never None)
        h_ptr = ode_tool._diagnostic_hint(
            "refused: a read that is neither of the frame nor of a run given",
            "x86_64", info={"hl_meta": {"loops": [], "var_map": []}},
        )
        self.assertIsNotNone(h_ptr)
        self.assertIn("maintains", h_ptr)


if __name__ == "__main__":
    unittest.main()
