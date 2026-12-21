#!/usr/bin/env python3
"""Causal acceptance & differential tests for Conditional Contracts & Disjunctive Invariants
(`paper/PROPOSALS/conditional-contracts.md`).

Exercises both x86-64 and AArch64 across both independent verifiers (`odeverify` in Lean 4
and `ode-verify2` in Rust) with `ODE_PROOF_CACHE=0`:
  - Disjunctive (`||`, `!=`, `!`) and conditional (`if c { P } else { Q }`) loop & join invariants
  - Top-level `&&` splitting and `true` dropping in `requires`, `ensures`, and `invariant`
  - Scalar relational and conditional `ensures` (`postfact`) with and without exact `result == EXPR`,
    both `trace` and kept-out-of-trace return types, and compositional calls
  - Negative controls: disjunctive trace-leak refusals (loop/join & call-site `postfact`),
    false `postfact`, `MAX_DISJ_BRANCHES = 8` overflow, non-scalar/colliding `postfact`
    wire-level refusals (dual-verifier parity), and `requires buf == ...` error hint.
"""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for _p in (HERE, ROOT / "lang", ROOT / "kcheck", ROOT / "core", ROOT / "arm64"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import ode_audit
import ode_unified

ODEVERIFY = HERE / ".lake" / "build" / "bin" / "odeverify"
VERIFY2 = HERE / "verify2-rs" / "target" / "release" / "ode-verify2"
X86_TAB = ROOT / "core" / "x86.tab"
ARM_TAB = ROOT / "arm64" / "arm64.tab"
TARGETS = ("x86_64", "arm64")


def _pack(src_text, target, c_abi=True):
    os.environ["ODE_PROOF_CACHE"] = "0"
    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / "t.ode"
        obj = Path(td) / "t.o"
        src.write_text(src_text, encoding="utf-8")
        return ode_audit.pack_verified(
            str(src), str(obj), target=target, c_abi=c_abi, verifier="both"
        )


def _run_both_raw(tab, stmt_text, proof_text):
    with tempfile.TemporaryDirectory() as td:
        sp = Path(td) / "s.statement"
        pp = Path(td) / "p.proof"
        sp.write_text(stmt_text, encoding="utf-8")
        pp.write_text(proof_text, encoding="utf-8")
        r1 = subprocess.run([str(ODEVERIFY), str(tab), str(sp), str(pp)], capture_output=True, text=True)
        r2 = subprocess.run([str(VERIFY2), str(tab), str(sp), str(pp)], capture_output=True, text=True)
        return r1, r2


class TestConditionalContracts(unittest.TestCase):
    def test_01_disjunctive_loop_invariant_and_neq(self):
        src = """
extern "C" fn count_flag(n: vartime u64 in 0..100) -> vartime u64
    ensures result == 0 || result == 1
    stack(0)
{
    var flag: vartime u64 := 0
    for i in 0..n
        invariant i <= n, flag == 0 || flag == 1, i != 1000
    {
        if i == 3 {
            flag := 1
        }
    }
    return flag
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                res = _pack(src, arch)
                self.assertEqual(res["verdict"], "shown")

    def test_02_conditional_if_else_invariant_join_and_conj_split(self):
        src = """
extern "C" fn mode_acc(mode: vartime u64 in 0..2, n: vartime u64 in 0..100) -> vartime u64
    requires n < 100 && true
    ensures if mode == 0 { result == 0 } else { result <= n }
    stack(0)
{
    var acc: vartime u64 := 0
    for i in 0..n
        invariant true && i <= n && (if mode == 0 { acc == 0 } else { acc <= i })
    {
        if mode == 1 {
            acc := acc + 1
        }
    }
    var res: vartime u64 := acc
    if mode == 0 {
        res := 0
    }
    join invariant if mode == 0 { res == 0 } else { res <= n }
    return res
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                res = _pack(src, arch)
                self.assertEqual(res["verdict"], "shown")

    def test_03_scalar_relational_postfact_across_calls(self):
        src = """
fn clamp_len(x: vartime u64, lim: vartime u64) -> vartime u64
    ensures result <= lim, result <= x
    stack(0)
{
    if x < lim {
        return x
    }
    return lim
}

extern "C" fn safe_read(buf: []vartime u8, want: vartime u64) -> vartime u64
    requires buf.len > 0
    ensures result <= 255
    stack(64)
{
    let n: vartime u64 = buf.len - 1
    let idx: vartime u64 = clamp_len(want, n)
    let b: vartime u64 = buf[idx]
    return b
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                res = _pack(src, arch)
                self.assertEqual(res["verdict"], "shown")

    def test_04_conditional_if_else_postfact_across_calls(self):
        src = """
fn tag_nonzero(n: vartime u64) -> vartime u64
    ensures if n == 0 { result == 0 } else { result == 1 }
    stack(0)
{
    if n == 0 {
        return 0
    }
    return 1
}

extern "C" fn use_tag(n: vartime u64) -> vartime u64
    ensures if n == 0 { result == 10 } else { result == 11 }
    stack(64)
{
    let t: vartime u64 = tag_nonzero(n)
    return 10 + t
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                res = _pack(src, arch)
                self.assertEqual(res["verdict"], "shown")

    def test_05_non_trace_relational_postfact(self):
        src = """
fn blind_min(a: u64, b: u64) -> u64
    ensures result <= a, result <= b
    stack(0)
{
    let d: u64 = select(a < b, a, b)
    return d
}

extern "C" fn caller_min(a: u64, b: u64) -> u64
    ensures result <= a && result <= b
    stack(64)
{
    let m: u64 = blind_min(a, b)
    return m
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                res = _pack(src, arch)
                self.assertEqual(res["verdict"], "shown")

    def test_06_named_return_with_equation_and_postfact(self):
        src = """
extern "C" fn inc_bounded(x: vartime u64 in 0..100) -> (ans: vartime u64)
    ensures ans == x + 1, ans <= 100, ans >= 1
    stack(0)
{
    return x + 1
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                res = _pack(src, arch)
                self.assertEqual(res["verdict"], "shown")

    def test_07_neg_disjunctive_invariant_trace_leak_refused(self):
        src = """
extern "C" fn bad_loop(n: vartime u64 in 0..10, s: u64 in 0..2) -> u64
    ensures result == s
    stack(0)
{
    var acc: u64 := s
    for i in 0..n
        invariant i <= n, acc == 0 || acc == 1
    {
        acc := acc
    }
    return acc
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                with self.assertRaises(ode_audit.PackProofError) as ctx:
                    _pack(src, arch)
                self.assertIn("disjunctive invariant", str(ctx.exception))

    def test_08_neg_disjunctive_postfact_trace_leak_refused(self):
        src = """
fn bit_of(x: u64 in 0..2) -> u64
    ensures result == 0 || result == 1
    stack(0)
{
    return x
}

extern "C" fn call_blind_disj(x: u64 in 0..2) -> u64
    ensures result <= 1
    stack(64)
{
    let b: u64 = bit_of(x)
    return b
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                with self.assertRaises(ode_audit.PackProofError) as ctx:
                    _pack(src, arch)
                self.assertIn("disjunctive `postfact`", str(ctx.exception))

    def test_09_neg_false_postfact_refused(self):
        src_bad_rel = """
extern "C" fn bad_rel(n: vartime u64 in 0..100) -> vartime u64
    ensures result <= n
    stack(0)
{
    return n + 1
}
"""
        src_bad_disj = """
extern "C" fn bad_disj(n: vartime u64 in 0..10) -> vartime u64
    ensures result == 0 || result == 1
    stack(0)
{
    return 2
}
"""
        for arch in TARGETS:
            with self.subTest(kind="rel", arch=arch):
                with self.assertRaises(ode_audit.PackProofError):
                    _pack(src_bad_rel, arch)
            with self.subTest(kind="disj", arch=arch):
                with self.assertRaises(ode_audit.PackProofError):
                    _pack(src_bad_disj, arch)

    def test_10_neg_branch_cap_exceeded_refused(self):
        # 4 independent disjunctive postfacts on a callee -> 2^4 = 16 > MAX_DISJ_BRANCHES = 8.
        stmt = "\n".join([
            "fn h",
            "machine x86-64",
            "arg x number",
            "result r",
            "postfact (bin || (bin == (name r) (num 0)) (bin == (name r) (num 1)))",
            "postfact (bin || (bin == (name r) (num 0)) (bin == (name r) (num 1)))",
            "postfact (bin || (bin == (name r) (num 0)) (bin == (name r) (num 1)))",
            "postfact (bin || (bin == (name r) (num 0)) (bin == (name r) (num 1)))",
            "stack 0",
            "i 0 5 .mov 32 (.reg .rax) (.imm 0)",
            "i 5 6 .ret",
            "fn caller",
            "machine x86-64",
            "arg x number",
            "result r",
            "stack 8",
            "i 0 5 .call h",
            "i 5 6 .ret",
            "",
        ])
        proof = "\n".join([
            "for h",
            "t left",
            "t left",
            "t left",
            "t left",
            "for caller",
            "",
        ])
        r1, r2 = _run_both_raw(X86_TAB, stmt, proof)
        self.assertNotEqual(r1.returncode, 0, f"odeverify accepted >8 branches:\n{r1.stdout}\n{r1.stderr}")
        self.assertNotEqual(r2.returncode, 0, f"ode-verify2 accepted >8 branches:\n{r2.stdout}\n{r2.stderr}")
        self.assertIn("branch cap", r1.stdout + r1.stderr)
        self.assertIn("branch cap", r2.stdout + r2.stderr)

    def test_11_neg_non_scalar_postfact_and_collision_refused(self):
        # Case A: postfact naming a byte buffer arg (not scalar).
        stmt_buf = "\n".join([
            "fn f",
            "machine x86-64",
            "arg buf bytes 4",
            "result r",
            "postfact (bin == (name buf) (num 0))",
            "stack 0",
            "i 0 5 .mov 32 (.reg .rax) (.imm 0)",
            "i 5 6 .ret",
            "",
        ])
        # Case B: parameter named `result` colliding with return name in postfact.
        stmt_col = "\n".join([
            "fn f",
            "machine x86-64",
            "arg result number",
            "result r",
            "postfact (bin <= (name r) (name result))",
            "stack 0",
            "i 0 5 .mov 32 (.reg .rax) (.imm 0)",
            "i 5 6 .ret",
            "",
        ])
        proof = "for f\n"
        for label, st in (("non_scalar", stmt_buf), ("collision", stmt_col)):
            with self.subTest(case=label):
                r1, r2 = _run_both_raw(X86_TAB, st, proof)
                self.assertNotEqual(r1.returncode, 0, f"odeverify accepted {label}:\n{r1.stdout}\n{r1.stderr}")
                self.assertNotEqual(r2.returncode, 0, f"ode-verify2 accepted {label}:\n{r2.stdout}\n{r2.stderr}")

    def test_12_requires_whole_buffer_eq_error_hint(self):
        src = """
spec fn zeros() -> [4]u8 { [0, 0, 0, 0] }
extern "C" fn f(buf: [4]u8) -> u64
    requires buf == zeros()
    ensures result == 0
    stack(0)
{
    return 0
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            _pack(src, "x86_64")
        self.assertIn("whole byte-array equality is not allowed in `requires`", str(ctx.exception))

    def test_13_conditional_ensures_result_eq_over_buffer_spec(self):
        src = """
spec fn is_ok(src: []u8, n: nat) -> nat {
    if n >= 2 && src[0] == 7 { 1 } else { 0 }
}
spec fn payload(src: []u8, n: nat) -> nat {
    if n >= 2 { src[1] + 1 } else { 0 }
}
extern "C" fn check_hdr(src: []vartime u8) -> vartime u64 in 0..257
    requires src.len <= 64
    ensures if is_ok(src, src.len) == 1 { result == payload(src, src.len) } else { result == 0 }
    stack(0)
{
    if src.len < 2 { return 0 }
    if src[0] != 7 { return 0 }
    return u64(src[1]) + 1
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                res = _pack(src, arch)
                self.assertEqual(res["verdict"], "shown")

    def test_14_root_parser_preserves_exact_source_lines(self):
        exp_dir = str(ROOT / "paper" / "EXPERIMENTS")
        if exp_dir not in sys.path:
            sys.path.insert(0, exp_dir)
        import syntax_variants as sv
        # Deliberately pad lines 1..10 with comments so any AST re-print would shift line 22 -> line 11.
        src = (
            "// line 1\n// line 2\n// line 3\n// line 4\n// line 5\n"
            "// line 6\n// line 7\n// line 8\n// line 9\n// line 10\n"
            'extern "C" vartime fn miss_inv(n: u64 in 0..10) -> u64\n'
            "    ensures result == n\n"
            "    stack(32)\n"
            "{\n"
            "    var acc: u64 := 0\n"
            "    for i in 0..n\n"
            "        invariant i <= n\n"
            "        decreases n - i\n"
            "    {\n"
            "        acc := acc + 1\n"
            "    }\n"
            "    return acc\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory(prefix="ode_rparse_") as td:
            p = Path(td) / "miss_inv.ode"
            o = Path(td) / "miss_inv.o"
            p.write_text(src, encoding="utf-8")
            with self.assertRaises(ode_audit.PackProofError) as ctx:
                ode_audit.pack_verified(
                    str(p), str(o), target="x86_64", c_abi=True, verifier="both",
                    root_parser=lambda txt, src: sv.parse_variant(txt, "mode", src=src),
                )
            diag = ctx.exception.format_diagnostic()
            self.assertIn("miss_inv.ode:20", diag)
            self.assertIn("acc := acc + 1", diag)
            self.assertIn("line 16", diag)


if __name__ == "__main__":
    unittest.main()
