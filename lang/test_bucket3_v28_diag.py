#!/usr/bin/env python3
"""Causal tests for v28 Bucket-3 diagnostic fixes (all zero-reliance-set):
  1. Spec-expression parse errors in `maintains`/`join`/`check`/`decreases`/`writes`
     report the real `.ode` file/line and operator hints (instead of `line 1: name expected`).
  2. Multi-split `inline fn` with wrapping `+%`/`-%` warns against `inline fn ... returns`
     and `need below` with mod-2^64 wrap quotients advises a plain helper `fn` or direct range tests.
  3. Single-line `if cond { return C }` inside a loop fires `early-return check:`.
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "core")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_hl
import ode_tool
import ode_unified


class TestBucket3V28Diag(unittest.TestCase):
    def test_01_spec_clause_parse_error_shows_source_line_and_operator_hints(self):
        src_shift = """def pow2(n) { if n == 0 then 1 else 2 * pow2(n - 1) }

fn shift_maintains(n: number) -> u64
    requires n <= 8
    returns pow2(n) below 512
    trace depends on n
{
    var p: u64 := 1
    for i in 0..n
        maintains p == 1 << i
    {
        p := p * 2
    }
    return p
}
"""
        for arch in ("x86_64", "arm64"):
            with self.assertRaises(ode_unified.UnifiedErr, msg=arch) as ctx:
                p = ode_unified.parse_unified(src_shift, src="shift.ode", c_abi_fn="shift_maintains")
                ode_unified.target_source_view(p, arch, "shift.ode")
            msg = str(ctx.exception)
            self.assertIn("shift.ode: line 9", msg, msg)
            self.assertIn("1 << i", msg, msg)
            self.assertIn("<<", msg, msg)
            self.assertIn("* 2", msg, msg)

        src_bit = """fn bit_check(a: u8) -> u64
    returns a % 2 below 2
    trace depends on nothing
{
    let r: u64 := a & 1
    join maintains r == (a & 1)
    return r
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx2:
            p2 = ode_unified.parse_unified(src_bit, src="bit.ode", c_abi_fn="bit_check")
            ode_unified.target_source_view(p2, "arm64", "bit.ode")
        msg2 = str(ctx2.exception)
        self.assertIn("bit.ode: line 6", msg2, msg2)
        self.assertIn("a & 1", msg2, msg2)
        self.assertIn("bitwise", msg2.lower(), msg2)

    def test_02_inline_fn_wrap_split_cap_and_need_below_wrap_hint(self):
        src_wrap_inline = """def dec(c) {
    if 97 <= c && c <= 122 then c - 65
    else if 50 <= c && c <= 55 then c + 8
    else 0
}

inline fn dec_c(c: u8) -> u64 {
    let r1 := select((c -% 97) <= 25, c -% 65, 0)
    return select((c -% 50) <= 5, c +% 8, r1)
}

fn two_dec(a: n bytes, n: number) -> u64
    requires n >= 2
    returns dec(a[0]) + dec(a[1])
    trace depends on n
{
    let x := dec_c(a[0])
    let y := dec_c(a[1])
    return x + y
}
"""
        for arch in ("x86_64", "arm64"):
            with self.assertRaises(ode_unified.UnifiedErr, msg=arch) as ctx:
                p = ode_unified.parse_unified(src_wrap_inline, src="wrap_inl.ode", c_abi_fn="two_dec")
                ode_unified.target_source_view(p, arch, "wrap_inl.ode")
            msg = str(ctx.exception)
            self.assertIn("make `dec_c` a plain `fn`", msg, msg)
            self.assertIn("wrap", msg.lower(), msg)
            self.assertNotIn("(or give the `inline fn` that clause", msg, msg)

        # Also test `_diagnostic_hint` when `need below` has mod-2^64 wrap quotient facts
        reason = (
            "need below (arithmetic fact not shown from 109 inequalities in context)\n"
            "  cannot show: v65 (byte 0..255) >= 97\n"
            "  relevant facts:\n"
            "    18446744073709551616*v68 + v69 >= v65 + 2^64 - 97\n"
        )
        arith = {
            "goal": "v65 (byte 0..255) >= 97",
            "facts": [
                "v65 <= 255",
                "18446744073709551616*v68 + v69 >= v65 + 2^64 - 97",
            ],
        }
        hint = ode_tool._diagnostic_hint(
            reason,
            "arm64",
            info={"hl_meta": {"loops": []}},
            contract={},
            row={"hl_src": "let d1 := decode_char(src[si + 1])"},
            arith=arith,
            contracts={},
            spec_text="",
        )
        self.assertIn("plain", hint.lower(), hint)
        self.assertIn("-%", hint, hint)

    def test_03_single_line_if_early_return_check(self):
        info = {
            "hl_meta": {
                "loops": [{
                    "kind": "while",
                    "line": 80,
                    "end_line": 141,
                    "maintains": ["f <= fuel", "m1__ebpf_run(prog, fuel, arg1) == m1__ebpf_step(prog, pc, f, r0, r1, r2, r3)"],
                    "decreases": "f",
                    "writes": [],
                }]
            }
        }
        contract = {"returns": "m1__ebpf_run(prog, fuel, arg1)"}
        row_single = {
            "asm": "ret",
            "line": 119,
            "hl_src": "if pc + 1 >= 4294967296 { return 4294967296 }",
        }
        notes = ode_tool._obligation_site_notes("need compare", "x86_64", info, row_single, None, contract=contract)
        joined = "\n".join(notes)
        self.assertIn("early-return check:", joined, joined)
        self.assertIn("return 4294967296", joined, joined)

        # Non-return line should not emit early-return check even inside a loop
        row_other = {"asm": "ret", "line": 120, "hl_src": "let x := 1"}
        notes_other = ode_tool._obligation_site_notes("need compare", "x86_64", info, row_other, None, contract=contract)
        self.assertNotIn("early-return check:", "\n".join(notes_other))


if __name__ == "__main__":
    unittest.main()
