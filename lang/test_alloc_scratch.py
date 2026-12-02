#!/usr/bin/env pypy3
"""x86-64 allocator: a second scratch register (r10) joins the variable pool
when every expression in the function needs at most one temporary register."""
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ode_hl


class TestAllocScratch(unittest.TestCase):
    def test_01_r10_allocated_when_exprs_need_one_temp(self):
        lines = [f"let v{i}: u64 := a + {i + 1}" for i in range(12)]
        lines.append("let s: u64 := v11 + 1")
        for i in range(12):
            lines.append(f"s := s + v{i}")
        lines.append("s := s + b")
        lines.append("return s")
        res = ode_hl.lower_hl_block("f_r10", "a: u64, b: u64", lines, 1, "x86_64")
        self.assertEqual(res["spills"], 0)
        regs = {loc for _nm, _role, loc, _note in res["var_map"]}
        self.assertIn("r10", regs)


if __name__ == "__main__":
    unittest.main()
