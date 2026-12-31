#!/usr/bin/env python3
"""Causal acceptance & differential tests for Conditional Contracts & Disjunctive Invariants
(`paper/PROPOSALS/conditional-contracts.md`).

Exercises both x86-64 and AArch64 across both independent verifiers (`accord-verify-lean` in Lean 4
and `accord-verify-rust` in Rust) with `ODE_PROOF_CACHE=0`:
  - Disjunctive (`||`, `!=`, `!`) and conditional (`if c { P } else { Q }`) loop & join invariants
  - Top-level `&&` splitting and `true` dropping in `requires`, `ensures`, and `invariant`
  - Scalar relational and conditional `ensures` (`postfact`) with and without exact `result == EXPR`,
    both `trace` and kept-out-of-trace return types, and compositional calls
  - Choices (`||`, `!=`, `if`) on values kept out of the trace (`paper/PROPOSALS/a-choice-is-a-fact.md`):
    many choices in one state, choices taken apart at return, before an index or a branch, and over definitions;
  - Negative controls: branch on a choice about a value kept out of the trace, false `postfact`, non-scalar/colliding `postfact`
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

ODEVERIFY = HERE / ".lake" / "build" / "bin" / "accord-verify-lean"
VERIFY2 = HERE / "verify2-rs" / "target" / "release" / "accord-verify-rust"
TARGETS = ("x86_64", "arm64")


def _pack(src_text, target):
    os.environ["ODE_PROOF_CACHE"] = "0"
    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / "t.ode"
        obj = Path(td) / "t.o"
        src.write_text(src_text, encoding="utf-8")
        return ode_audit.pack_verified(
            str(src), str(obj), target=target, verifier="both"
        )


def _run_both_raw(stmt_text, proof_text):
    with tempfile.TemporaryDirectory() as td:
        sp = Path(td) / "s.statement"
        pp = Path(td) / "p.proof"
        sp.write_text(stmt_text, encoding="utf-8")
        pp.write_text(proof_text, encoding="utf-8")
        r1 = subprocess.run([str(ODEVERIFY), "--statement", str(sp), str(pp)], capture_output=True, text=True)
        r2 = subprocess.run([str(VERIFY2), "--statement", str(sp), str(pp)], capture_output=True, text=True)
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

    def test_03_a_result_that_is_handed_on_with_what_is_said_of_it(self):
        """`return f(...)` is a jump to `f`, whatever the two contracts say. What `f` promises is taken at its return. (A constant bound of a private function is in the type of its result.)"""
        source = """fn small(x: u64, y: u64) -> u64
    requires x < 5, y < 5
    ensures CALLEE
    stack(0)
{
    return x + y
}

extern "C" fn both(x: u64, y: u64) -> u64
    requires x < 5, y < 5
    ensures CALLER
    stack(64)
{
    return small(x, y)
}
"""
        equal, typed, more, bound = "result == x + y", "result == x + y, result < 9", "result == x + y, result < x + 5", "result < 9"
        for callee, caller in ((equal, equal), (typed, equal), (equal, more), (more, equal), (more, more), (bound, bound)):
            text = source.replace("CALLEE", callee).replace("CALLER", caller)
            for arch in TARGETS:
                with self.subTest(callee=callee, caller=caller, arch=arch):
                    lines = [l.split("#")[0].split("//")[0].strip() for l in ode_unified.parse_unified(text, "t.ode", target=arch)["fns_by_name"]["both"]["impls"][arch]["lines"]]
                    self.assertTrue(any(l in ("jmp small", "b small") for l in lines), lines)
                    self.assertEqual(_pack(text, arch)["verdict"], "shown")
            if caller != equal:
                with self.subTest("a bound that is false by one", callee=callee, caller=caller), self.assertRaises(ode_audit.PackProofError):
                    _pack(text.replace("result < 9", "result < 8").replace("x + 5", "x + 4"), "x86_64")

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

    def test_06_result_with_equation_and_postfact(self):
        src = """
extern "C" fn inc_bounded(x: vartime u64 in 0..100) -> vartime u64
    ensures result == x + 1, result <= 100, result >= 1
    stack(0)
{
    return x + 1
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                res = _pack(src, arch)
                self.assertEqual(res["verdict"], "shown")

    def test_07_choice_invariant_on_hidden_value_shown_and_branch_refused(self):
        shown = """
extern "C" fn good_loop(n: vartime u64 in 0..8, s0: u64) -> u64
    ensures result == 0 || result == 1
    stack(64)
{
    var i: vartime u64 := 0
    var s: u64 := s0
    var r: u64 := s & 1
    while i < n
        invariant i <= n, r == 0 || r == 1
        decreases n - i
    {
        r := select((s & 1) == 0, r, 1)
        s := s >> 1
        i := i + 1
    }
    return r
}
"""
        refused = """
extern "C" fn leak_loop(n: vartime u64 in 0..8, s: u64 in 0..2) -> u64
    ensures result <= 1
    stack(0)
{
    var acc: u64 := s
    for i in 0..n
        invariant i <= n, acc == 0 || acc == 1
    {
        if acc == 0 { acc := 1 } else { acc := 0 }
    }
    return acc
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                self.assertEqual(_pack(shown, arch)["verdict"], "shown")
                with self.assertRaises(Exception):
                    _pack(refused, arch)

    def test_08_choice_promise_on_hidden_value_shown(self):
        clamp = """
fn clamp(x: u64) -> u64
    ensures result <= 100, (x <= 100 && result == x) || (100 < x && result == 100)
    stack(0)
{
    return select(x < 100, x, 100)
}
"""
        ignored = clamp + """
extern "C" fn g(x: u64) -> u64
    ensures result <= 101
    stack(64)
{
    let r: u64 = clamp(x)
    return r + 1
}
"""
        opened = clamp + """
extern "C" fn g(x: u64 in 0..50) -> u64
    ensures result == x + 1
    stack(64)
{
    let r: u64 = clamp(x)
    return r + 1
}
"""
        wrong = clamp + """
extern "C" fn g(x: u64) -> u64
    ensures result == x + 1
    stack(64)
{
    let r: u64 = clamp(x)
    return r +% 1
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                self.assertEqual(_pack(ignored, arch)["verdict"], "shown")
                self.assertEqual(_pack(opened, arch)["verdict"], "shown")
                with self.assertRaises(ode_audit.PackProofError):
                    _pack(wrong, arch)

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

    def test_10_ten_choices_index_dead_branch_and_definition(self):
        bit = """
fn bit(x: u64) -> u64
    ensures result <= 1, result == 0 || result == 1
    stack(0)
{
    return x & 1
}
"""
        bitv = """
fn bitv(x: vartime u64) -> vartime u64
    ensures result == 0 || result == 1
    stack(0)
{
    return x & 1
}
"""
        ten = bit + 'extern "C" fn g(x: u64) -> u64\n    ensures result <= 10\n    stack(128)\n{\n' + "\n".join(
            f"    let a{i}: u64 = bit(x >> {i})" if i else "    let a0: u64 = bit(x)" for i in range(10)
        ) + "\n    return " + " +% ".join(f"a{i}" for i in range(10)) + "\n}\n"
        idx = bitv + """
extern "C" fn g(a: [2]u64, x: vartime u64) -> u64
    ensures result == a[0] || result == a[1]
    stack(64)
{
    let i: vartime u64 = bitv(x)
    return a[i]
}
"""
        dead = bitv + """
extern "C" fn g(x: vartime u64) -> u64
    ensures result == 7
    stack(64)
{
    let i: vartime u64 = bitv(x)
    if i == 2 { return 99 }
    return 7
}
"""
        defs = """
spec fn double(x: u64) -> u64 { (2 * x) % (1 << 64) }
fn either_def(x: u64) -> u64
    ensures result == double(x) || result == 0
    stack(0)
{
    return select(x < 1000, x +% x, 0)
}
extern "C" fn g(x: u64) -> u64
    ensures result == 0 || result == (double(x) + 1) % (1 << 64)
    stack(64)
{
    let r: u64 = either_def(x)
    return select(r == 0, 0, r +% 1)
}
"""
        for name, src in (("ten", ten), ("index", idx), ("dead", dead), ("def", defs)):
            for arch in TARGETS:
                with self.subTest(case=name, arch=arch):
                    self.assertEqual(_pack(src, arch)["verdict"], "shown")

    def test_10b_disjunctive_promise_threads_state_to_later_promises(self):
        # Found by hunt7: when a promise `A || B` introduces divisions or opens definitions in its chosen arm,
        # ProveMain threads that state to the promises after it, matching `Core.establish`.
        src = """
spec fn dbl(x: nat) -> nat { 2 * x }
spec fn low(x: nat) -> nat { x % 256 }
fn hh(mut a: [2]u64, x: u64, y: u64 in 0..4294967296) -> u64
    ensures result == x, a[0..1] == [x], a[1..2] == [x]
    ensures result >= dbl(old(a)[0]) || x >= a[1], low(result) <= dbl(x) || old(a)[0] + a[1] <= a[0]
    stack(64)
{
    a[0] := x
    a[1] := x
    return x
}
extern "C" fn h(x: u64, mut a: [2]u64, y: u64 in 0..4294967296) -> u64
    ensures a[0..1] == [x], a[1..2] == [x]
    ensures result >= dbl(old(a)[0]) || x >= a[1], low(result) <= dbl(x) || old(a)[0] + a[1] <= a[0]
    stack(128)
{
    return hh(a, x, y)
}
"""
        for arch in TARGETS:
            with self.subTest(arch=arch):
                self.assertEqual(_pack(src, arch)["verdict"], "shown")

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
                r1, r2 = _run_both_raw(st, proof)
                self.assertNotEqual(r1.returncode, 0, f"accord-verify-lean accepted {label}:\n{r1.stdout}\n{r1.stderr}")
                self.assertNotEqual(r2.returncode, 0, f"accord-verify-rust accepted {label}:\n{r2.stdout}\n{r2.stderr}")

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
        import ode2_parse
        # Deliberately pad lines 1..10 with comments so any AST re-print would shift line 20 -> line 10.
        src = (
            "// line 1\n// line 2\n// line 3\n// line 4\n// line 5\n"
            "// line 6\n// line 7\n// line 8\n// line 9\n// line 10\n"
            'extern "C" fn miss_inv(n: vartime u64 in 0..10) -> vartime u64\n'
            "    ensures result == n\n"
            "    stack(32)\n"
            "{\n"
            "    var acc: vartime u64 := 0\n"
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
                    str(p), str(o), target="x86_64", verifier="both",
                    root_parser=lambda txt, src: ode2_parse.parse_ode2(txt, src=src),
                )
            diag = ctx.exception.format_diagnostic()
            self.assertIn("miss_inv.ode:20", diag)
            self.assertIn("acc := acc + 1", diag)
            self.assertIn("line 16", diag)

    def test_13_a_promised_equality_has_a_value(self):
        """`f(x) == g(x)` is shown only where both have a value; that neither has one is no promise kept."""
        def source(defs, says, param="u64"):
            return f"""{defs}
extern "C" fn a(x: {param}) -> u64
    ensures result == 0
    ensures {says}
    stack(0)
{{
    return 0
}}
"""
        minus, plus, thing = ("spec fn f(x: nat) -> nat { %s }" % e for e in ("5 - x", "5 + x", "[1, 2, 3][x]"))
        refused = {
            "the same use": source(minus, "f(x) == f(x)"),
            "two definitions": source(minus + "\nspec fn g(x: nat) -> nat { 5 - x }", "f(x) == g(x)"),
            "past the end": source(thing, "f(x) == f(x)"),
            "beside what is so": source(minus, "x == x && f(x) == f(x)"),
            "or what is not": source(minus, "x < x || f(x) == f(x)"),
        }
        shown = {
            "a value for every x": source(plus, "f(x) == f(x)"),
            "a value for each x that is allowed": source(minus, "f(x) == f(x)", "u64 in 0..6"),
            "two definitions": source(plus + "\nspec fn g(x: nat) -> nat { f(x) }", "f(x) == g(x)"),
            "or what is so": source(minus, "x == x || f(x) == f(x)"),
            "a value that a loop worked out": """
spec fn sum(n: nat) -> nat decreases n { if n == 0 { 0 } else { sum(n - 1) + 1 } }
extern "C" fn a(n: vartime u64 in 0..100) -> vartime u64
    ensures result <= 100
    ensures sum(n) == sum(n)
    stack(0)
{
    var s: vartime u64 := 0
    for i in 0..n
        invariant s == sum(i), s <= i
    {
        s := s + 1
    }
    return s
}
""",
        }
        for arch in TARGETS:
            for name, src in refused.items():
                with self.subTest(refused=name, arch=arch), self.assertRaises(ode_audit.PackProofError):
                    _pack(src, arch)
            for name, src in shown.items():
                with self.subTest(shown=name, arch=arch):
                    self.assertEqual(_pack(src, arch)["verdict"], "shown")
        # Each verifier by itself, of a proof that says no more than that the two uses are the same one.
        code = "fn a\nmachine x86-64\narg x number\nreturns (num 0)\npostfact (bin == (call f (name x)) (call f (name x)))\nstack 0\ni 0 5 .mov 32 (.reg .rax) (.imm 0)\ni 5 6 .ret\n"
        for sign, proof, want in (("-", "for a\n", 1), ("-", "for a\nt open 0\n", 1), ("+", "for a\n", 1), ("+", "for a\nt open 0\n", 0)):
            for r in _run_both_raw(code + f"def f x = (bin {sign} (num 5) (name x))\n", proof):
                with self.subTest(sign=sign, proof=proof):
                    self.assertEqual(r.returncode, want, r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
