#!/usr/bin/env python3
"""Direct unit tests for shared HL AST and contract helpers."""
import os
import sys
import unittest
from types import SimpleNamespace

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import hl_ast
import ode_tool


class TestHlAstHelpers(unittest.TestCase):
    def test_iter_real_asm_skips_metadata_blocks(self):
        lines = [
            "",
            "@loop:",
            "place {",
            "  mov rax, 1",
            "  fact x == 0",
            "}",
            "check {",
            "  add rbx, 2",
            "}",
            "wrap",
            "  add rax, rbx",
            "  ret",
        ]
        self.assertEqual(list(hl_ast.iter_real_asm(lines)), ["add rax, rbx", "ret"])

    def test_fold_expr_substitutes_and_enforces_u64_policy(self):
        e = hl_ast.BinOp("+", hl_ast.Var("i", 1), hl_ast.Num(3, 1), 1)
        folded = hl_ast._fold_expr(e, {"i": 4}, require_u64=False)
        self.assertIsInstance(folded, hl_ast.Num)
        self.assertEqual(folded.val, 7)

        neg = hl_ast.BinOp("-", hl_ast.Var("i", 1), hl_ast.Num(5, 1), 1)
        # require_u64=False folds negative intermediate values (used in unroll index math)
        f_any = hl_ast._fold_expr(neg, {"i": 2}, require_u64=False)
        self.assertIsInstance(f_any, hl_ast.Num)
        self.assertEqual(f_any.val, -3)
        # require_u64=True refuses negative u64 folding
        f_u64 = hl_ast._fold_expr(neg, {"i": 2}, require_u64=True)
        self.assertIsInstance(f_u64, hl_ast.BinOp)

    def test_cget_handles_dict_object_and_none(self):
        self.assertEqual(ode_tool._cget({"args": [("x", "u64")]}, "args", []), [("x", "u64")])
        self.assertEqual(ode_tool._cget(SimpleNamespace(args=[("y", "u8")]), "args", []), [("y", "u8")])
        self.assertEqual(ode_tool._cget(None, "args", []), [])


if __name__ == "__main__":
    unittest.main()
