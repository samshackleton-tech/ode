#!/usr/bin/env python3
"""Causal tests for Commit 172: Crucible Run 2 Step 7 & Step 8 fixes.

1. `lang/ode_hl.py` + `lang/ode_unified.py`: reject wrong call arity at compile time
   with exact expected parameter count & names (prevents silent partial-arg calls like
   `cc.chacha20_block(block, kn, 0)` omitting `knn`).
2. `lang/ode_tool.py`: do NOT mislabel a negative-constant `requires` precondition
   failure (`cannot show: -44 >= 0`) at a `call`/`bl` site as `call/bl stack budget exhausted`
   when `local_frame + return_slot + callee_stack <= caller_stack`.
"""
import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for p in ("lang", "core", "proof-core", "kcheck"):
    sys.path.insert(0, os.path.join(ROOT, p))

import ode_hl
import ode_tool
import ode_unified

SRC_WRONG_ARITY_FEW = """\
fn helper4(a: u64, b: u64, c: u64, d: u64) -> u64
    requires a < 100, b < 100, c < 100, d < 100
    returns a + b + c + d below 400
    trace depends on a, b, c, d
{
    return (a + b) + (c + d)
}

fn bad_caller(x: u64) -> u64
    requires x < 100
    returns x below 400
    trace depends on x
{
    return helper4(x, 1, 2)
}
"""


class Crucible2FixesTests(unittest.TestCase):
    def test_01_call_arity_mismatch_rejected_with_param_names(self):
        """Calling a 4-arg function with 3 args must fail at lowering on both ISAs with param names."""
        parsed = ode_unified.parse_unified(SRC_WRONG_ARITY_FEW, src="arity.ode", c_abi_fn="bad_caller")
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                fn = parsed["fns_by_name"]["bad_caller"]
                hl_err = fn["impls"][arch].get("hl_err") or ""
                self.assertIn("expects 4 argument(s)", hl_err, f"{arch}: missing arity error: {hl_err!r}")
                self.assertIn("(a, b, c, d)", hl_err, f"{arch}: missing param names: {hl_err!r}")
                self.assertIn("got 3", hl_err, f"{arch}: missing actual count: {hl_err!r}")

    def test_02_call_negative_const_precondition_vs_stack_budget_hint(self):
        """Negative-constant goal at `call` must only blame stack budget when stack actually overflows."""
        contracts = {
            "caller": {"stack": 1536},
            "callee": {"stack": 1024},
        }
        row = {"asm": "call callee", "line": 150}
        arith = {"raw_goals": [[-44]]}

        # Case A: frame 480 + 8 + 1024 = 1512 <= 1536 -> stack FITS, so `-44 >= 0` is a precondition failure!
        info_fits = {"hl_meta": {"local_stack": 480}}
        hint_fits = ode_tool._diagnostic_hint(
            "need entail", "x86_64", info=info_fits, contract=contracts["caller"],
            row=row, arith=arith, contracts=contracts,
        )
        self.assertNotIn("stack budget exhausted", hint_fits, f"falsely blamed stack budget: {hint_fits}")
        self.assertIn("requires", hint_fits, f"should mention callee requires: {hint_fits}")

        # Case B: frame 520 + 8 + 1024 = 1552 > 1536 -> stack genuinely overflows!
        info_over = {"hl_meta": {"local_stack": 520}}
        hint_over = ode_tool._diagnostic_hint(
            "need entail", "x86_64", info=info_over, contract=contracts["caller"],
            row=row, arith=arith, contracts=contracts,
        )
        self.assertIn("stack budget exhausted", hint_over, f"missed genuine stack overflow: {hint_over}")


if __name__ == "__main__":
    unittest.main()
