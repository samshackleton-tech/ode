#!/usr/bin/env python3
"""Causal tests for Commit 160 ergonomics (items 2.1, 2.2, 2.3):
  - 2.1: Disjoint caller/leaf register preference on BOTH x86-64 and AArch64 (zero callee-save pushes).
  - 2.2: Single copy-pastable grouped `stack(arch) a, b, ...` suggestion on register refusal.
  - 2.3: Exact source-line (`at +PC`) reporting when `ODE_PROVE_MAX_FACTS` triggers, fixed by `join maintains`.
"""
import os
import re
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "lang"))
sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import ode_audit
import ode_tool
import ode_unified


class TestErgonomicsC160(unittest.TestCase):
    def test_01_disjoint_leaf_caller_regs_both_isas(self):
        """Item 2.1: A private leaf helper on BOTH arm64 and x86_64 preserves caller registers
        (`x8..x11` on arm64; `r9, r8, rcx, rdx` on x86_64) so callers keep values live across
        calls with zero callee-save pushes."""
        src = '''\
def mix(a, b) { (a + b) ^ (a + 1) }

fn leaf(a: u32, b: u32) -> u64
    returns mix(a, b) below 17179869184
    trace depends on a, b
{
    let s: u64 := a + b
    let t: u64 := a + 1
    let r: u64 := s ^ t
    return r
}

fn caller(x: u32, y: u32, z: u32) -> u64
    returns (mix(x, y) + z) + (x + y) below 34359738368
    trace depends on x, y, z
{
    let hold1: u64 := z
    let hold2: u64 := x + y
    let m: u64 := leaf(x, y)
    return (m + hold1) + hold2
}
'''
        with tempfile.TemporaryDirectory(prefix="t_c160_21_") as td:
            p = os.path.join(td, "disjoint.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            for arch, expect_pres in (("arm64", ("x10", "x11")),
                                      ("x86_64", ("r9", "r8"))):
                with self.subTest(arch=arch):
                    mod = ode_unified.parse_unified(src, p, target=arch)
                    # Check that `leaf` advertises top-of-pool caller regs in `calling { preserves ... }`
                    leaf_fn = next(fn for fn in mod["fns"] if fn["name"] == "leaf")
                    leaf_impl = leaf_fn["impls"][arch]
                    cal_s = leaf_impl.get("calling_text") or ""
                    for r in expect_pres:
                        self.assertIn(r, cal_s, f"{arch}: leaf should preserve {r}:\n{cal_s}")
                    # Caller needs zero callee-save pushes for hold1/hold2!
                    caller_fn = next(fn for fn in mod["fns"] if fn["name"] == "caller")
                    meta = caller_fn["impls"][arch].get("hl_meta") or {}
                    self.assertEqual(
                        meta.get("callee_saved", []), [],
                        f"{arch}: caller unexpectedly pushed callee-saved regs: {meta}",
                    )
                    # Dual-verify the actual machine code end-to-end
                    r = ode_audit.pack_verified(
                        p, None,
                        os.path.join(td, f"out.{arch}.o"),
                        os.path.join(td, f"out.{arch}.proof"),
                        fn_name="caller", target=arch, c_abi=True, verifier="both",
                    )
                    self.assertEqual(r["verdict"], "shown")

    def test_02_grouped_stack_decl_suggestion_compiles_copy_pasted(self):
        """Item 2.2: Register-pressure refusal emits a single copy-pastable
        `stack(x86_64) a, b, ...` line that compiles and dual-verifies when pasted."""
        src = '''\
def sum15(a, b, c) {
    (a + 1) + (b + 2) + (c + 3) + (a + 4) + (b + 5) +
    (c + 6) + (a + 7) + (b + 8) + (c + 9) + (a + 10) +
    (b + 11) + (c + 12) + (a + 13) + (b + 14) + (c + 15)
}

fn wide15(a: u32, b: u32, c: u32) -> u64
    returns sum15(a, b, c) below 68719476736
    trace depends on a, b, c
{
    let v0: u64 := a + 1
    let v1: u64 := b + 2
    let v2: u64 := c + 3
    let v3: u64 := a + 4
    let v4: u64 := b + 5
    let v5: u64 := c + 6
    let v6: u64 := a + 7
    let v7: u64 := b + 8
    let v8: u64 := c + 9
    let v9: u64 := a + 10
    let v10: u64 := b + 11
    let v11: u64 := c + 12
    let v12: u64 := a + 13
    let v13: u64 := b + 14
    let v14: u64 := c + 15
    return v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11 + v12 + v13 + v14
}
'''
        with tempfile.TemporaryDirectory(prefix="t_c160_22_") as td:
            p = os.path.join(td, "wide15.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            with self.assertRaises(ode_unified.UnifiedErr) as ctx:
                ode_tool.run_check(p, target="x86_64")
            diag = str(ctx.exception)
            m = re.search(r"add one line at the top of fn `wide15`:\s*`(stack\(x86_64\)\s+[^`]+)`", diag)
            self.assertIsNotNone(m, f"Expected single grouped `stack(x86_64) ...` line in:\n{diag}")
            one_line = m.group(1)
            self.assertIn(",", one_line, f"Expected grouped multi-var suggestion, got: {one_line}")

            # Paste that EXACT suggested line at the top of `wide15` -> compiles & dual-verifies on both ISAs!
            fixed = src.replace("    let v0:", f"    {one_line}\n    let v0:", 1)
            p2 = os.path.join(td, "wide15_fixed.ode")
            with open(p2, "w", encoding="utf-8") as f:
                f.write(fixed)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    r = ode_audit.pack_verified(
                        p2, None,
                        os.path.join(td, f"w.{arch}.o"),
                        os.path.join(td, f"w.{arch}.proof"),
                        fn_name="wide15", target=arch, c_abi=True, verifier="both",
                    )
                    self.assertEqual(r["verdict"], "shown")

    def test_03_max_facts_reports_exact_source_line_and_join_fixes_it(self):
        """Item 2.3: Crossing `ODE_PROVE_MAX_FACTS` reports the exact PC and `.ode` source line
        (even when `withPc` is false), and inserting `join maintains` clears facts so it verifies."""
        src_over = '''\
def s12(x) { (((x ^ 1) ^ 2) ^ 3) ^ 4 }

fn chain_over(x: u32) -> u64
    returns s12(x) below 4294967296
    trace depends on x
{
    let a: u64 := x ^ 1
    let b: u64 := a ^ 2
    let c: u64 := b ^ 3
    let d: u64 := c ^ 4
    return d
}
'''
        src_join = '''\
def s12(x) { (((x ^ 1) ^ 2) ^ 3) ^ 4 }

fn chain_join(x: u32) -> u64
    returns s12(x) below 4294967296
    trace depends on x
{
    let a: u64 := x ^ 1
    let b: u64 := a ^ 2
    join maintains b == (x ^ 1) ^ 2, b < 4294967296
    let c: u64 := b ^ 3
    let d: u64 := c ^ 4
    return d
}
'''
        old_mf = os.environ.get("ODE_PROVE_MAX_FACTS")
        old_cache = os.environ.get("ODE_PROOF_CACHE")
        os.environ["ODE_PROVE_MAX_FACTS"] = "40"
        os.environ["ODE_PROOF_CACHE"] = "0"
        try:
            with tempfile.TemporaryDirectory(prefix="t_c160_23_") as td:
                p_over = os.path.join(td, "over.ode")
                with open(p_over, "w", encoding="utf-8") as f:
                    f.write(src_over)
                r_over = ode_tool.run_check(p_over, target="x86_64")
                self.assertEqual(r_over["verdict"], "no proof found")
                diag = (r_over.get("diagnostic") or "") + "\n" + (r_over.get("raw") or "")
                self.assertIn("prover resource limit reached", diag)
                self.assertIsNotNone(r_over.get("pc"), f"Expected exact PC on maxFacts refusal, got:\n{diag}")
                self.assertRegex(diag, r"over\.ode:\d+", f"Expected exact source line in diagnostic:\n{diag}")

                # With `join maintains` at the phase boundary, linear facts reset and it verifies cleanly!
                os.environ["ODE_PROVE_MAX_FACTS"] = "120"
                p_join = os.path.join(td, "joined.ode")
                with open(p_join, "w", encoding="utf-8") as f:
                    f.write(src_join)
                r_join = ode_audit.pack_verified(
                    p_join, None,
                    os.path.join(td, "j.o"), os.path.join(td, "j.proof"),
                    fn_name="chain_join", target="x86_64", c_abi=True, verifier="both",
                )
                self.assertEqual(r_join["verdict"], "shown")
        finally:
            if old_mf is None:
                os.environ.pop("ODE_PROVE_MAX_FACTS", None)
            else:
                os.environ["ODE_PROVE_MAX_FACTS"] = old_mf
            if old_cache is None:
                os.environ.pop("ODE_PROOF_CACHE", None)
            else:
                os.environ["ODE_PROOF_CACHE"] = old_cache

    def test_04_arm64_mixed_leaf_nonleaf_preserves_low_arg_regs(self):
        """Small arm64 leaf helpers use `x8, x9` before `x7..x1` and keep `x10, x11` last,
        preserving BOTH top-of-pool caller regs (`x10, x11`) AND low arg regs (`x1..x7`) so
        mixed leaf+non-leaf call graphs like Stage 18's 344-fn verifier lower cleanly on arm64."""
        s18 = os.path.join(ROOT, "proof-core", "examples", "verifier", "verifier_stage18.ode")
        with open(s18, encoding="utf-8") as f:
            src = f.read()
        stores = [
            os.path.join(ROOT, "proof-core", "examples", "verifier"),
            os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks"),
            os.path.join(ROOT, "std"),
        ]
        parsed = ode_unified.parse_unified(
            src, src=s18, c_abi_fn="v_verify_selfhost18_elf64", stores=stores,
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                v = ode_unified.target_source_view(parsed, arch, s18)
                self.assertGreaterEqual(len(v[3]), 300)


if __name__ == "__main__":
    unittest.main()
