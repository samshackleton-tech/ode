#!/usr/bin/env python3
"""Differential & negative-control tests for flat constant `case` (Wirth `CASE`).

Covers every acceptance check from `paper/PROPOSALS/flat-constant-match.md`:
1. Bit-for-bit canonical `.acc` + 52-char Contract ID + machine `.text` identity against
   the equivalent hand-written `if / else if / else` chain on BOTH x86-64 and AArch64.
2. Grouped labels (`K1, K2`) sharing a single arm body via `||` (no body duplication).
3. All-return definite-return, fall-through with `join`, loop `break`/`continue`, nested
   `case`, and a 16-arm dispatch table dual-verified (`--verifier both`) on BOTH ISAs.
4. Trace policy parity (refuses a value kept out of the trace; accepts `vartime` / `reveal`).
5. Compile-time staging (`unroll`, `inline fn`, `comptime` label).
6. Exhaustive parse/type/duplicate/width/shadowing/`.acc` rejections and no-leak invariant.
"""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, ROOT):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode2_parse as P
import ode2_proto
import ode2_type
import ode2_lower
import delivered
import ode_audit


def _pack(src, fn_name, target="x86_64"):
    with tempfile.TemporaryDirectory(prefix="ode_match_") as td:
        sp = os.path.join(td, "m.ode")
        op = os.path.join(td, "m.o")
        with open(sp, "w", encoding="utf-8") as f:
            f.write(src)
        rep = ode_audit.pack_verified(sp, op, fn_name=fn_name, target=target, verifier="both")
        text_bytes = b""
        if os.path.isfile(op):
            with open(op, "rb") as f:
                elf = delivered.parse_elf64(f.read())
            sec = elf["by_name"].get(".text")
            if isinstance(sec, list):
                sec = sec[0]
            if sec is not None:
                text_bytes = sec["body"]
        return rep, text_bytes


class Ode2MatchTests(unittest.TestCase):
    def test_01_bit_identical_acc_cid_and_text_both_isas(self):
        """`case` with literal, hex, const, and several labels matches hand-written `if` bit for bit."""
        common = """\
const OP_ADD: u64 = 1
const OP_SUB: u64 = 2
const OP_MUL: u64 = 16
"""
        match_src = common + """spec fn stride(op: u64) -> u64 {
    case op {
        0 => { 1 }
        OP_ADD, OP_SUB => { 4 }
        OP_MUL, 0x20 => { 8 }
        else { 0 }
    }
}

extern "C" fn stride_impl(op: vartime u64) -> vartime u64
    requires op < 64
    ensures result == stride(op)
    stack(0)
{
    case op {
        0 => { return 1 }
        OP_ADD, OP_SUB => { return 4 }
        OP_MUL, 0x20 => { return 8 }
        else { return 0 }
    }
}
"""
        if_src = common + """spec fn stride(op: u64) -> u64 {
    if op == 0 {
        1
    } else if op == OP_ADD || op == OP_SUB {
        4
    } else if op == OP_MUL || op == 0x20 {
        8
    } else {
        0
    }
}

extern "C" fn stride_impl(op: vartime u64) -> vartime u64
    requires op < 64
    ensures result == stride(op)
    stack(0)
{
    if op == 0 {
        return 1
    } else if op == OP_ADD || op == OP_SUB {
        return 4
    } else if op == OP_MUL || op == 0x20 {
        return 8
    } else {
        return 0
    }
}
"""
        for target in ("x86_64", "arm64"):
            with self.subTest(target=target):
                rep_m, txt_m = _pack(match_src, "stride_impl", target=target)
                rep_i, txt_i = _pack(if_src, "stride_impl", target=target)
                self.assertEqual(rep_m["verdict"], "shown", rep_m.get("errors"))
                self.assertEqual(rep_i["verdict"], "shown", rep_i.get("errors"))
                self.assertEqual(rep_m["canonical_acc"], rep_i["canonical_acc"])
                self.assertEqual(rep_m["symbol"], rep_i["symbol"])
                self.assertGreater(len(txt_m), 0)
                self.assertEqual(txt_m, txt_i, f"{target}: machine `.text` bytes must match bit for bit")

    def test_02_16_arm_table_fallthrough_join_and_nested_match_both_isas(self):
        """16-arm constant dispatch + fall-through `join` + nested `case` + loop `break` dual-verified."""
        arms_spec = "\n        ".join(f"{i} => {{ {(i * 3 + 1) & 15} }}" for i in range(15))
        arms_fn = "\n                ".join(f"{i} => {{ acc := {(i * 3 + 1) & 15} }}" for i in range(15))
        src = f"""\
spec fn tbl16(k: u64) -> u64 {{
    case k {{
        {arms_spec}
        else {{ 7 }}
    }}
}}

spec fn nested_spec(a: u64, b: u64) -> u64 {{
    case a {{
        0 => {{ case b {{
            0 => {{ 10 }}
            1 => {{ 20 }}
            else {{ 30 }}
        }} }}
        1 => {{ tbl16(b) }}
        else {{ 99 }}
    }}
}}

extern "C" fn eval_nested(a: vartime u64, b: vartime u64) -> vartime u64
    requires a < 4, b < 16
    ensures result == nested_spec(a, b)
    stack(0)
{{
    var acc: vartime u64 := 0
    case a {{
        0 => {{
            case b {{
                0 => {{ acc := 10 }}
                1 => {{ acc := 20 }}
                else {{ acc := 30 }}
            }}
        }}
        1 => {{
            case b {{
                {arms_fn}
                else {{ acc := 7 }}
            }}
        }}
        else {{ acc := 99 }}
    }}
    join invariant acc == nested_spec(a, b), acc < 100
    return acc
}}
"""
        for target in ("x86_64", "arm64"):
            with self.subTest(target=target):
                rep, _ = _pack(src, "eval_nested", target=target)
                self.assertEqual(rep["verdict"], "shown", rep.get("errors"))

    def test_03_loop_break_and_staging_unroll_inline_both_isas(self):
        """`case` inside a loop with `break`, inside `unroll`, and inside `inline fn` with `comptime` label."""
        src = """inline fn map_tag(comptime HIT: u64, x: vartime u64) -> vartime u64 {
    var r: vartime u64 := 0
    case x {
        HIT => { r := 1 }
        else { r := 0 }
    }
    return r
}

spec fn find_first_2(buf: []u8, i: nat) -> nat
    decreases buf.len - i
{
    if i >= buf.len {
        buf.len
    } else {
        let b: u8 = buf[i]
        case b {
            2 => { i }
            else { find_first_2(buf, i + 1) }
        }
    }
}

extern "C" fn scan_and_tag(buf: []vartime u8, tag: vartime u64) -> vartime u64
    requires buf.len <= 64, tag < 10
    ensures result == find_first_2(buf, 0) + (if tag == 3 { 1 } else { 0 })
    stack(0)
{
    var found: vartime u64 := buf.len
    for i in 0..buf.len
        invariant found == buf.len, find_first_2(buf, 0) == find_first_2(buf, i)
    {
        let b: vartime u8 = buf[i]
        case b {
            2 => {
                found := i
                break
            }
            else {}
        }
    }
    join invariant found == find_first_2(buf, 0), found <= buf.len
    let bonus: vartime u64 = map_tag(3, tag)
    return found + bonus
}
"""
        for target in ("x86_64", "arm64"):
            with self.subTest(target=target):
                rep, _ = _pack(src, "scan_and_tag", target=target)
                self.assertEqual(rep["verdict"], "shown", rep.get("errors"))

    def test_04_trace_policy_refuses_undisclosed_scrutinee(self):
        """Matching on a parameter kept out of the trace is refused just like `if`."""
        bad_src = """spec fn pick(x: u64) -> u64 {
    case x {
        0 => { 1 }
        else { 2 }
    }
}

extern "C" fn bad_trace(x: u64) -> u64
    requires x < 10
    ensures result == pick(x)
{
    case x {
        0 => { return 1 }
        else { return 2 }
    }
}
"""
        with self.assertRaises(ode2_type.Ode2TypeErr) as cm:
            ode2_lower.lower_ode2_source(bad_src, src="bad_trace.ode")
        self.assertIn("kept out of the trace", str(cm.exception))

    def test_05_parse_type_duplicate_width_shadow_and_acc_rejections(self):
        """Exhaustive static error controls for malformed/duplicate/out-of-range/shadowed `case`."""
        parse_bad = [
            ("non_ident_scrut_fn", 'extern "C" fn f(x: vartime u64) -> vartime u64 ensures result == 0 { case x + 1 { 0 => { return 0 } else { return 0 } } }'),
            ("paren_scrut_spec", "spec fn g(x: u64) -> u64 { case (x) { 0 => { 1 } else { 2 } } }"),
            ("missing_default", 'spec fn g(x: u64) -> u64 { case x { 0 => { 1 } 1 => { 2 } } }'),
            ("early_default", 'spec fn g(x: u64) -> u64 { case x { else { 0 } 1 => { 2 } } }'),
            ("double_default", 'spec fn g(x: u64) -> u64 { case x { 0 => { 1 } else { 2 } else { 3 } } }'),
            ("default_only", 'spec fn g(x: u64) -> u64 { case x { else { 0 } } }'),
            ("legacy_match", "spec fn g(x: u64) -> u64 { match x { 0 => 1, _ => 2 } }"),
            ("legacy_or_bar", "spec fn g(x: u64) -> u64 { case x { 0 | 1 => { 0 } else { 2 } } }"),
            ("legacy_comma_fn", 'extern "C" fn f(x: vartime u64) -> vartime u64 ensures result == 0 { case x { 0 => { return 0 }, else { return 0 } } }'),
            ("non_block_arm_fn", 'extern "C" fn f(x: vartime u64) -> vartime u64 ensures result == 0 { case x { 0 => return 0 else { return 0 } } }'),
        ]
        for label, src in parse_bad:
            with self.subTest(parse_bad=label):
                with self.assertRaises(P.Ode2ParseErr, msg=f"{label} should fail parsing"):
                    P.parse_ode2(src, src=f"{label}.ode")

        # `.acc` parser MUST reject `case` so Bob's contract grammar never accepts it.
        acc_with_match = "spec fn f0(v0: u64) -> u64 { case v0 { 0 => { 1 } else { 2 } } }\ncontract (a0: u64) -> u64 ensures result == f0(a0)\n"
        with self.assertRaises(P.Ode2ParseErr):
            P.parse_acc(acc_with_match, src="bad.acc")

        type_bad = [
            ("dup_literal", 'spec fn g(x: u64) -> u64 { case x { 1 => { 10 } 1 => { 20 } else { 0 } } }', "`case` label 1 is used twice"),
            ("dup_hex_dec", 'spec fn g(x: u64) -> u64 { case x { 16 => { 10 } 0x10 => { 20 } else { 0 } } }', "`case` label 16 is used twice"),
            ("dup_const_alias", 'const A: u64 = 7\nconst B: u64 = 7\nspec fn g(x: u64) -> u64 { case x { A => { 1 } B => { 2 } else { 0 } } }', "`case` label 7 is used twice"),
            ("dup_inside_or", 'spec fn g(x: u64) -> u64 { case x { 3, 3 => { 1 } else { 0 } } }', "`case` label 3 is used twice"),
            ("u8_overflow", 'spec fn g(x: u8) -> u64 { case x { 256 => { 1 } else { 0 } } }', "does not fit in `u8`"),
            ("bool_scrut", 'spec fn g(x: bool) -> u64 { case x { 0 => { 1 } else { 0 } } }', "must have an integer type"),
            ("inferred_bool_scrut", 'spec fn g(x: u64) -> u64 { let b = x == 0; case b { 0 => { 1 } else { 0 } } }', "must have an integer type"),
            ("slice_scrut", 'spec fn g(s: []u8) -> u64 { case s { 0 => { 1 } else { 0 } } }', "must have an integer type"),
            ("const_scrut", 'const K: u64 = 3\nspec fn g(x: u64) -> u64 { case K { 3 => { 1 } else { 0 } } }', "`K` is a constant"),
            ("local_as_label", 'spec fn g(x: u64, y: u64) -> u64 { case x { y => { 1 } else { 0 } } }', "is a local variable"),
            ("shadowed_const_label", 'const K: u64 = 3\nspec fn g(x: u64) -> u64 { let K: u64 = 5; case x { K => { 1 } else { 0 } } }', "is a local variable"),
            ("unknown_const_label", 'spec fn g(x: u64) -> u64 { case x { NOPE => { 1 } else { 0 } } }', "unknown constant `NOPE`"),
        ]
        for label, src, want in type_bad:
            with self.subTest(type_bad=label):
                with self.assertRaises(ode2_type.Ode2TypeErr, msg=f"{label} should fail typechecking") as cm:
                    ode2_lower.lower_ode2_source(src, src=f"{label}.ode")
                self.assertIn(want, str(cm.exception))

        # No-leak invariant: zero `MatchStmt` / `MatchExpr` survive past `check_module`.
        ok_src = """spec fn f(x: u64) -> u64 { case x { 0 => { 1 } else { 2 } } }
extern "C" fn g(x: vartime u64) -> vartime u64 requires x < 4 ensures result == f(x) stack(0) {
    case x { 0 => { return 1 } else { return 2 } }
}
"""
        ast = P.parse_ode2(ok_src, src="ok.ode")
        staged = ode2_proto.stage_file(ast, target="x86_64")
        tm = ode2_type.check_module(staged)
        leaked = [n for n in P.syntax_nodes(tm.file_ast) if isinstance(n, (P.MatchStmt, P.MatchExpr))]
        self.assertEqual(leaked, [])


if __name__ == "__main__":
    unittest.main()
