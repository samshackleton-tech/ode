#!/usr/bin/env python3
"""Causal regression tests for Crucible 23 (c642) Step 4-9 fixes."""
import os
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck", "paper/EXPERIMENTS"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode2_parse
import ode_audit
import ode_unified
import odec
import run_suite




class TestCrucible23Fixes(unittest.TestCase):
    def test_01_join_before_loop_coalescing_both_isas(self):
        """Redundant `join invariant` immediately before a loop whose invariant covers the
        join's facts coalesces cleanly and verifies `shown` on both x86-64 and AArch64;
        non-covered collisions still refuse and name both constructs."""
        src_ok = """spec fn sum_to(n: nat) -> nat
    decreases n
{
    if n == 0 { 0 } else { sum_to(n - 1) + 1 }
}

extern "C" fn count_up(flag: vartime u64, n: vartime u64 in 0..100) -> u64
    ensures result == sum_to(n)
    stack(0)
{
    var s: u64 := 0
    if flag == 0 {
        s := 0
    } else {
        s := 0
    }
    join invariant s == 0
    var i: u64 := 0
    for j in 0..n
        invariant s == sum_to(j), s <= j
    {
        s := s + 1
    }
    return s
}
"""
        # Exact identical-PC collision (zero instructions between `join invariant` and `while`!).
        src_same_pc = """spec fn id_n(n: nat) -> nat { n }

extern "C" fn loop_after_join(flag: vartime u64, n: vartime u64 in 0..100) -> u64
    ensures result == id_n(n)
    stack(0)
{
    var i: u64 := 0
    if flag == 0 {
        i := 0
    } else {
        i := 0
    }
    join invariant i <= n
    while i < n
        invariant i <= n
        decreases n - i
    {
        i := i + 1
    }
    return i
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c23_join_") as td:
            sp = os.path.join(td, "same_pc.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src_same_pc)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"same_pc_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="loop_after_join", target=arch, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

        src_conflict = """extern "C" fn bad_join(flag: vartime u64, n: vartime u64 in 0..100) -> u64
    ensures result == n
    stack(0)
{
    var i: u64 := 0
    if flag == 0 {
        i := 0
    } else {
        i := 0
    }
    join invariant i == 0
    while i < n
        invariant i <= n
        decreases n - i
    {
        i := i + 1
    }
    return i
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c23_conf_") as td:
            cp = os.path.join(td, "conflict.ode")
            with open(cp, "w", encoding="utf-8") as f:
                f.write(src_conflict)
            with self.assertRaises(ode_unified.UnifiedErr) as ctx:
                odec.compile_info(cp, "bad_join", target="x86_64")
        msg = str(ctx.exception)
        self.assertIn("join invariant", msg)
        self.assertIn("loop invariant", msg)

    def test_02_local_buffer_prefix_rejected_at_lowering(self):
        """`out[0..i] == buf[0..i]` for local array `buf` fails at the invariant source line."""
        src = """spec fn id4(a: [4]u8) -> [4]u8 { [a[i] for i in 0..4] }

extern "C" fn copy_bad(out dst: [4]u8, src: [4]u8)
    ensures dst == id4(src)
    stack(64)
{
    var buf: [4]u8
    for i in 0..4
        invariant dst[0..i] == buf[0..i]
    {
        dst[i] := src[i]
    }
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified.parse_unified(src, "<local_prefix>", target="arm64")
        self.assertIn("cannot reference local buffer `buf`", str(ctx.exception))

    def test_03_decreases_join_cites_actual_measure(self):
        """Upward-counting measure `256 - s` reports `256 - s`, not `s < s_entry`."""
        src = """extern "C" fn up_join(n: vartime u64 in 0..256) -> u64
    ensures result == 256
    stack(0)
{
    var s: u64 := n
    while s < 256
        invariant s <= 256
        decreases 256 - s
    {
        if s < 255 {
            s := s + 1
        } else {
            s := s + 1
        }
        join invariant s <= 256
    }
    return s
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c23_dec_") as td:
            dp = os.path.join(td, "up_join.ode")
            with open(dp, "w", encoding="utf-8") as f:
                f.write(src)
            with self.assertRaises(ode_unified.UnifiedErr) as ctx:
                odec.compile_info(dp, "up_join", target="x86_64")
        msg = str(ctx.exception)
        self.assertIn("256 - s", msg)
        self.assertNotIn("s < s_entry", msg)

    def test_04_contextual_fn_mix_and_requires_diagnostics(self):
        """`fn mix` and `spec fn mix` parse cleanly; `requires` accepts record field comparisons and `spec fn` calls while refusing `out` reads."""
        mod = ode2_parse.parse_ode2(
            "spec fn mix(x: u64) -> u64 { x }\n"
            "extern \"C\" fn mix(x: u64) -> u64 ensures result == mix(x) stack(0) { return x }\n",
            src="<mix>",
        )
        self.assertEqual([it.name for it in mod.items], ["mix", "mix"])

        src_field = """record Pair { ss: u64, se: u64, }
extern "C" fn ok_req(d: Pair) -> u64
    requires d.ss <= d.se
    ensures result == 0
    stack(0)
{
    return 0
}
"""
        src_call = """\
spec fn f(x: u64) -> u64 { x }
extern "C" fn ok_call_req(x: u64, y: u64) -> u64
    requires y == f(x)
    ensures result == 0
    stack(0)
{
    return 0
}
"""
        for arch in ("x86_64", "arm64"):
            ode_unified.parse_unified(src_field, "<req_field>", target=arch)
            ode_unified.parse_unified(src_call, "<req_call>", target=arch)

        src_out = """\
extern "C" fn bad_out_req(out dst: [4]u8) -> u64
    requires dst[0] < 5
    ensures dst == [0, 0, 0, 0], result == 0
    stack(0)
{
    for i in 0..4 invariant dst[0..i] == [0 for j in 0..i] { dst[i] := 0 }
    return 0
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx_out:
            ode_unified.parse_unified(src_out, "<req_out>", target="x86_64")
        self.assertIn("holds nothing at entry", str(ctx_out.exception))

    def test_05_harness_classifiers_and_lpt_schedule(self):
        """Both Crucible 23 `other` messages classify cleanly and slow x25519 jobs launch first."""
        m1 = "refused: the 13-byte call output must cover whole 4-byte words of a writable run or whole 8-byte cells of the caller's frame"
        m2 = "refused: a write at a place not known apart from one written before: not here yet"
        self.assertEqual(run_suite.classify_failure("pack", m1, 1), "call_write_contract")
        self.assertEqual(run_suite.classify_failure("pack", m2, 1), "place_error")
        # Secondary block must not override a primary `need entail` refusal:
        combo = "refused in f:\n  need entail\nalso, other functions in this file also fail proof:\n  - fn g: " + m1
        self.assertEqual(run_suite.classify_failure("pack", combo, 1), "arith_need_entail")

        jobs = [
            ({"id": "zstd_frame_decode"}, "anthropic/claude-haiku-5.5", "x86_64", "exp_prompt"),
            ({"id": "zstd_huffman_literals"}, "anthropic/claude-haiku-5.5", "arm64", "exp_prompt"),
            ({"id": "x25519"}, "openai/gpt-6.2-astra", "x86_64", "exp_selfload"),
            ({"id": "x25519"}, "openai/gpt-6.2-sol", "arm64", "exp_prompt"),
        ]
        ordered = run_suite.schedule_jobs_lpt(jobs)
        self.assertEqual(ordered[0][0]["id"], "x25519")
        self.assertEqual(ordered[1][0]["id"], "x25519")
        self.assertEqual(ordered[-1][1], "anthropic/claude-haiku-5.5")


if __name__ == "__main__":
    unittest.main()
