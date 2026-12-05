#!/usr/bin/env python3
"""Causal tests for Ode Crucible Run 1 Step 7 & Step 8 fixes:
1. `lang/hl_inline.py`: passing explicit `stack var` variables to an `inline fn`
   must NOT silently un-spill them into fresh non-stack `arg_*` registers (which
   caused register exhaustion on `chacha20_poly1305` R1/R4 in Crucible Run 1).
2. `lang/ode_tool.py`: stack-buf-across-loop diagnostic emits canonical
   `unroll r in 0..7 { ... }` syntax rather than legacy `for r in 0..7 unroll`.
"""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)

import ode_audit
import ode_tool
import ode_unified


SRC_INLINE_STACK_VARS = """\
fn add6(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64
    requires a < 1000, b < 1000, c < 1000, d < 1000, e < 1000, f < 1000
    returns (((a + b) + c) + ((d + e) + f)) below 6000
    trace depends on a, b, c, d, e, f
{
    let lo: u64 := (a + b) + c
    let hi: u64 := (d + e) + f
    return lo + hi
}

inline fn step_accum(
    var acc: u64,
    s0: u64, s1: u64, s2: u64, s3: u64, s4: u64, s5: u64
) {
    // Each stack var s0..s5 is read TWICE across 6-arg calls (mirroring Poly1305 `absorb`
    // calling `add_mod_p_w_fn` / `mul_mod_p_w_fn` with `r0, r1, r2, b0, b1, b2`): before
    // Commit 168, `hl_inline.py` silently un-spilled all 6 into `arg_s0..arg_s5` registers,
    // immediately overflowing x86_64's 5 callee-saved registers!
    let t0: u64 := add6(acc, s0, s1, s2, s3, s4)
    let t1: u64 := add6(s0, s1, s2, s3, s4, s5)
    acc := add6(t0, t1, s0, s1, s2, s5)
}

fn caller_many_stack_vars(x: u64) -> u64
    requires x < 10
    returns ((((x + (x + 1)) + (x + 2)) + (((x + 3) + (x + 4)) + (x + 5)))
          + ((((x + 1) + (x + 2)) + (x + 3)) + (((x + 4) + (x + 5)) + (x + 6))))
          + ((x + 1) + (x + 2)) + ((x + 3) + (x + 6)) below 1000
    trace depends on x
    stack 256
{
    stack var s0: u64 := x + 1
    stack var s1: u64 := x + 2
    stack var s2: u64 := x + 3
    stack var s3: u64 := x + 4
    stack var s4: u64 := x + 5
    stack var s5: u64 := x + 6
    var acc: u64 := x
    step_accum(acc, s0, s1, s2, s3, s4, s5)
    return acc
}
"""


class Crucible1FixesTests(unittest.TestCase):
    def test_01_inline_fn_preserves_explicit_stack_vars_both_arches(self):
        with tempfile.TemporaryDirectory(prefix="ode_c168_") as td:
            src = os.path.join(td, "inl_stk.ode")
            with open(src, "w", encoding="utf-8") as f:
                f.write(SRC_INLINE_STACK_VARS)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        src, None,
                        os.path.join(td, f"{arch}.o"),
                        os.path.join(td, f"{arch}.proof"),
                        fn_name="caller_many_stack_vars", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"], arch)
                    self.assertTrue(res["verifiers"]["verify2"]["ok"], arch)
                    parsed = ode_unified.parse_unified(SRC_INLINE_STACK_VARS, src=src, c_abi_fn="caller_many_stack_vars")
                    caller = next(fn for fn in parsed["fns"] if fn["name"] == "caller_many_stack_vars")
                    meta = caller["impls"][arch].get("hl_meta") or {}
                    vmap = meta.get("var_map") or []
                    self.assertTrue(vmap, f"{arch}: missing var_map in hl_meta")
                    phantom_regs = [
                        (nm, loc) for nm, _kind, loc, _note in vmap
                        if "arg_s" in nm and not str(loc).startswith("[")
                    ]
                    self.assertEqual(phantom_regs, [], f"{arch}: inline fn silently un-spilled stack vars into regs: {vmap}")

    def test_02_ode_tool_stack_buf_loop_hint_uses_canonical_unroll(self):
        with open(os.path.join(HERE, "ode_tool.py"), encoding="utf-8") as f:
            txt = f.read()
        self.assertIn("unroll r in 0..7", txt)
        self.assertNotIn("for r in 0..7 unroll", txt)


if __name__ == "__main__":
    unittest.main()
