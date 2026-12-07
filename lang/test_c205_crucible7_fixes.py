#!/usr/bin/env python3
"""Causal tests for Crucible Run 7 Step 4-8 fixes:
1. `prove.py`: sibling `t held` resets direct nested `t open` depth (`tail_opens`) so
   multi-argument spec wrappers (e.g. `aead_fin_limb` with 6 sibling wrapper args) prove
   instead of failing with raw `need held`.
2. `prove.py`: deterministic scalar hypothesis collapse at `need spec` (`opened == 0`) so
   multi-limb loop-exit invariants (`acc1 == loop1_from(..., p, ...)`) collapse cleanly
   behind stale non-recursive calls before entering the next loop (`acc2`).
3. `ode_tool.py`: human-readable `need held` formatting (no raw `c K` / `m` wire leak),
   `requires` hint explicitly naming `spec.f(...)` calls, local-buf hint distinguishing
   multi-byte `.u32`/`.u64` reads and `join`-cleared `FrameRun`s, and `need compare`
   spec branch-order hint.
4. `crucible.py`: `triage_run` fallback when passed a `results-*.json` file, new
   `SMELL_PATTERNS` (`raw_need_held`, `framerun_join_or_multibyte`), and `Task` column
   in multi-task `Cell-by-Cell Outcomes` tables.
5. `zstd_frame_decode.json`: explicit `xxh_lib` implementation signatures and hash note.
"""
import json
import os
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "proof-core"))
sys.path.insert(0, str(ROOT / "paper" / "EXPERIMENTS"))

import crucible
import ode_audit
import ode_tool


class TestCrucible7Fixes(unittest.TestCase):
    def _pack_both_isos(self, src: str, fn_name: str):
        with tempfile.TemporaryDirectory(prefix="t_c205_") as td:
            sp = os.path.join(td, "prog.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for tgt in ("x86_64", "arm64"):
                out_o = os.path.join(td, f"out_{tgt}.o")
                out_p = os.path.join(td, f"out_{tgt}.proof")
                res = ode_audit.pack_verified(
                    sp, None, out_o, out_p,
                    fn_name=fn_name, target=tgt, c_abi=True, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{tgt}: {res}")

    def test_1_tail_opens_sibling_held_not_clipped(self):
        """Deeply nested multi-arg wrapper with >60 sibling `t open`s interleaved with `t held`
        (matching `aead_fin_limb` -> `aead_acc_len` -> `aead_add_len` -> `aead_acc_ct`) must not
        trip `tail_opens >= max(4, 2 * spec_max_open)` when each sibling resolves via `t held`."""
        src = """def core(x, k) { x + k }
def d1(x, k) { core(x, k) }
def d2(x, k) { d1(x, k) }
def d3(x, k) { d2(x, k) }
def d4(x, k) { d3(x, k) }
def pair4(x, a, b, c, d) { d4(x, a) + d4(x, b) + d4(x, c) + d4(x, d) }
def mid4(x, base) { pair4(x, base, base + 1, base + 2, base + 3) }
def outer16(x) { mid4(x, 0) + mid4(x, 4) + mid4(x, 8) + mid4(x, 12) }

fn core_fn(x: u64, k: u64) -> u64
    requires x < 50, k < 20
    returns core(x, k) below 100
    trace depends on nothing
{
    return x + k
}

fn entry6(x: u64) -> u64
    requires x < 50
    returns outer16(x) below 2000
    trace depends on nothing
    stack 256
{
    var s: u64 := 0
    unroll k in 0..16 {
        s += core_fn(x, k)
    }
    return s
}
"""
        self._pack_both_isos(src, "entry6")

    def test_2_loop_exit_hyp_collapse_chain(self):
        """3-limb loop1 exit (`acc1 == loop1_from(..., p, ...)`) behind open non-recursive
        `same` hypotheses (from opening a compound `r_limb` wrapper at loop1 entry, exactly as
        in Crucible 7 `chacha20_poly1305`) must collapse deterministically at `opened == 0`."""
        src = """def raw_k(z, i) { (z + i) % 16 }
def wrap_k(z, i) { raw_k(z, i) }
def sum_k(z) { wrap_k(z, 0) + wrap_k(z, 1) }

def step1(a, b, c, w) {
    if w == 0 then (a + 1) % 64
    else if w == 1 then (b + 2) % 64
    else (c + 3) % 64
}
def loop1_from(n1, p, a, b, c, w) {
    if p >= n1 then (if w == 0 then a else if w == 1 then b else c)
    else loop1_from(n1, p + 1, step1(a, b, c, 0), step1(a, b, c, 1), step1(a, b, c, 2), w)
}
def acc1(n1, w) { loop1_from(n1, 0, 0, 0, 0, w) }

def loop2_from(n2, q, a, b, c, w) {
    if q >= n2 then (if w == 0 then a else if w == 1 then b else c)
    else loop2_from(n2, q + 1, step1(a, b, c, 0), step1(a, b, c, 1), step1(a, b, c, 2), w)
}
def acc2(n1, n2, w) {
    loop2_from(n2, 0, acc1(n1, 0), acc1(n1, 1), acc1(n1, 2), w)
}

fn raw_fn(z: u64, i: u64) -> u64
    requires z < 16, i < 16
    returns raw_k(z, i) below 16
    trace depends on nothing
{
    return (z + i) & 15
}

fn step_fn(a: u64, b: u64, c: u64, w: u64) -> u64
    requires a < 64, b < 64, c < 64, w <= 2
    returns step1(a, b, c, w) below 64
    trace depends on w
{
    if w == 0 { return (a + 1) & 63 }
    if w == 1 { return (b + 2) & 63 }
    return (c + 3) & 63
}

fn chained_acc(n1: u64, n2: u64, z: u64) -> u64
    requires n1 <= 8, n2 <= 8, z < 16
    returns acc2(n1, n2, 0) below 64
    trace depends on n1, n2
    stack 256
{
    stack var k0: u64 := raw_fn(z, 0)
    stack var k1: u64 := raw_fn(z, 1)
    stack var ks: u64 := k0 + k1
    stack var a0: u64 := 0
    stack var a1: u64 := 0
    stack var a2: u64 := 0
    var p: u64 := 0
    while p < n1
        maintains p <= n1
        maintains a0 < 64, a1 < 64, a2 < 64
        maintains ks == sum_k(z)
        maintains acc1(n1, 0) == loop1_from(n1, p, a0, a1, a2, 0)
        maintains acc1(n1, 1) == loop1_from(n1, p, a0, a1, a2, 1)
        maintains acc1(n1, 2) == loop1_from(n1, p, a0, a1, a2, 2)
        decreases n1 - p
    {
        let na0 := step_fn(a0, a1, a2, 0)
        let na1 := step_fn(a0, a1, a2, 1)
        let na2 := step_fn(a0, a1, a2, 2)
        a0 := na0
        a1 := na1
        a2 := na2
        p += 1
    }
    var q: u64 := 0
    while q < n2
        maintains q <= n2
        maintains a0 < 64, a1 < 64, a2 < 64
        maintains acc2(n1, n2, 0) == loop2_from(n2, q, a0, a1, a2, 0)
        maintains acc2(n1, n2, 1) == loop2_from(n2, q, a0, a1, a2, 1)
        maintains acc2(n1, n2, 2) == loop2_from(n2, q, a0, a1, a2, 2)
        decreases n2 - q
    {
        let na0 := step_fn(a0, a1, a2, 0)
        let na1 := step_fn(a0, a1, a2, 1)
        let na2 := step_fn(a0, a1, a2, 2)
        a0 := na0
        a1 := na1
        a2 := na2
        q += 1
    }
    return a0
}
"""
        self._pack_both_isos(src, "chained_acc")

    def test_3_diag_need_held_no_raw_wire(self):
        msg, _ = ode_tool.format_source_diagnostic({}, 0, "f", "need held\nc 60\nm \n", target="arm64")
        self.assertNotIn("\n  c 60", msg)
        self.assertIn("need held:", msg)
        self.assertIn("hint:", msg)

    def test_4_diag_requires_spec_compare_and_framerun(self):
        h_req = ode_tool._diagnostic_hint(
            "refused: the contract of foo has a `requires` the verifier in Lean does not read yet",
            "arm64",
        )
        self.assertIn("spec.f(...)", h_req)

        info_buf = {
            "hl_meta": {
                "var_map": [("tmp", "buf[256]", "[sp+0]", "")],
                "loops": [{"line": 40}],
            },
            "stack_slots": {},
        }
        h_u32 = ode_tool._diagnostic_hint(
            "refused: a read that is neither of the frame nor of a run given",
            "x86-64",
            info=info_buf,
            row={"src": "let w := tmp.u32(p)"},
        )
        self.assertIn(".u32", h_u32)
        self.assertIn("byte-ensuring", h_u32)

        h_b = ode_tool._diagnostic_hint(
            "refused: a read that is neither of the frame nor of a run given",
            "x86-64",
            info=info_buf,
            row={"src": "let b := tmp[p]"},
        )
        self.assertIn("join", h_b)

        h_cmp = ode_tool._diagnostic_hint(
            "need compare\n...", "arm64", info={"hl_meta": {"loops": []}}
        )
        self.assertIn("branch order", h_cmp)

    def test_5_crucible_triage_smells_and_multitask_summary(self):
        smell_names = {n for n, _ in crucible.SMELL_PATTERNS}
        self.assertIn("raw_need_held", smell_names)
        self.assertIn("framerun_join_or_multibyte", smell_names)

        with tempfile.TemporaryDirectory(prefix="t_cruc_") as td:
            rj = pathlib.Path(td) / "results-demo.json"
            rj.write_text(json.dumps({
                "run_id": "demo",
                "total_cost_usd": 1.25,
                "strict_passes": 1,
                "verify2_passes": 1,
                "native_passes": 1,
                "failure_categories": {"arith_need_entail": 3},
                "cells": [
                    {"task": "t_a", "model": "openai/gpt-6.2-sol", "target": "x86_64", "arm": "exp_prompt",
                     "strict_pass": True, "total_cost_usd": 0.5, "total_api_s": 10.0, "total_tool_s": 2.0,
                     "rounds_used": 1, "round_categories": ["passed"]},
                    {"task": "t_b", "model": "openai/gpt-6.2-sol", "target": "arm64", "arm": "exp_prompt",
                     "strict_pass": False, "total_cost_usd": 0.75, "total_api_s": 12.0, "total_tool_s": 3.0,
                     "rounds_used": 3, "round_categories": ["arith_need_entail"] * 3},
                ],
            }), encoding="utf-8")
            tri = crucible.triage_run(rj)
            self.assertEqual(tri["fail_kinds"].get("arith_need_entail"), 3)
            md = crucible.build_summary_markdown(crucible_paths=[("Demo", rj)])
            self.assertIn("| Task | Model | Target | Arm |", md)
            self.assertIn("| `t_a` |", md)
            self.assertIn("| `t_b` |", md)

    def test_6_zstd_task_prompt_documents_xxh_lib(self):
        data = json.loads((ROOT / "paper" / "EXPERIMENTS" / "tasks" / "zstd_frame_decode.json").read_text())
        s = data["task_summary"]
        self.assertIn("eakntxuwpu5oqb23ytvsdemrqpths72232i4gqjo5pnhul2oz4yq", s)
        self.assertIn("zstd_xxh64_low32_256(buf: 256 bytes, n: u64)", s)
        self.assertIn("not the spec module", s.lower())


if __name__ == "__main__":
    unittest.main()
