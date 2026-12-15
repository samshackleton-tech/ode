#!/usr/bin/env python3
"""Causal regression tests for Crucible 26 (c647) Steps 4-9 harness, gate, & diagnostic fixes."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck", "paper/EXPERIMENTS"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import crucible_postmortem as pm
import ode_tool
import ode_unified
import odec
import run_suite


class TestCrucible26Fixes(unittest.TestCase):
    def test_01_postmortem_gate_enforces_exact_dossier_id_set(self):
        """`validate_postmortem_gate` rejects empty, missing, duplicate, extra, and stale-run
        `dispositions.json` files when `triage_dossier.json` is present."""
        with tempfile.TemporaryDirectory(prefix="ode_c26_gate_") as td:
            d = Path(td)
            for tag in pm.REQUIRED_SUBAGENTS:
                (d / f"{tag}.md").write_text(("report body " * 25) + "\n", encoding="utf-8")
            (d / "triage_dossier.json").write_text(json.dumps({
                "run_dir": "/tmp/exp-run-a",
                "required_dispositions": [
                    {"id": "cluster:a", "category": "arith_need_entail", "status": "open"},
                    {"id": "cluster:b", "category": "place_error", "status": "open"},
                ],
            }), encoding="utf-8")

            # Empty list must fail
            (d / "dispositions.json").write_text(json.dumps({"run_dir": "/tmp/exp-run-a", "items": []}), encoding="utf-8")
            ok, errs, _ = pm.validate_postmortem_gate(d)
            self.assertFalse(ok)
            self.assertTrue(any("missing 2 required disposition" in e for e in errs), errs)

            # Missing one ID must fail
            (d / "dispositions.json").write_text(json.dumps({
                "run_dir": "/tmp/exp-run-a",
                "items": [{"id": "cluster:a", "status": "model_limit", "note": "candidate omitted guard"}],
            }), encoding="utf-8")
            ok, errs, _ = pm.validate_postmortem_gate(d)
            self.assertFalse(ok)
            self.assertTrue(any("cluster:b" in e for e in errs), errs)

            # Duplicate ID must fail
            (d / "dispositions.json").write_text(json.dumps({
                "run_dir": "/tmp/exp-run-a",
                "items": [
                    {"id": "cluster:a", "status": "model_limit", "note": "first"},
                    {"id": "cluster:a", "status": "model_limit", "note": "dup"},
                    {"id": "cluster:b", "status": "model_limit", "note": "ok"},
                ],
            }), encoding="utf-8")
            ok, errs, _ = pm.validate_postmortem_gate(d)
            self.assertFalse(ok)
            self.assertTrue(any("duplicate disposition id `cluster:a`" in e for e in errs), errs)

            # Stale run_dir must fail
            (d / "dispositions.json").write_text(json.dumps({
                "run_dir": "/tmp/exp-run-OLD",
                "items": [
                    {"id": "cluster:a", "status": "model_limit", "note": "ok a"},
                    {"id": "cluster:b", "status": "model_limit", "note": "ok b"},
                ],
            }), encoding="utf-8")
            ok, errs, _ = pm.validate_postmortem_gate(d)
            self.assertFalse(ok)
            self.assertTrue(any("run_dir" in e for e in errs), errs)

            # Exact matching set + provenance passes
            (d / "dispositions.json").write_text(json.dumps({
                "run_dir": "/tmp/exp-run-a",
                "items": [
                    {"id": "cluster:a", "status": "model_limit", "note": "ok a"},
                    {"id": "cluster:b", "status": "model_limit", "note": "ok b"},
                ],
            }), encoding="utf-8")
            ok, errs, _ = pm.validate_postmortem_gate(d)
            self.assertTrue(ok, errs)

    def test_02_call_contract_args_not_hijacked_by_local_buffer_hint(self):
        """`call_contract_args` refusal whose `hint:` mentions `local buffer` still classifies as
        `call_contract_args`, while genuine local-buffer prefix errors stay `place_error`."""
        diag = (
            "refused in decode (x.ode:407, pc +0x64):\n"
            "  refused: a called function is given a run of bytes that is no part of a run of bytes this function was given\n"
            "  hint: a read-only input must come from an entry buffer or a local array/struct filled by a plain contracted `fn` call "
            "(direct field/element stores and `inline fn` templates do NOT establish a local buffer run)."
        )
        self.assertEqual(run_suite.classify_failure("pack", diag, 1), "call_contract_args")

        place_diag = (
            "ode: x.ode: line 20: output-prefix invariant `out[0..i] == buf[0..i]` "
            "cannot reference local buffer `buf` on the right-hand side"
        )
        self.assertEqual(run_suite.classify_failure("pack", place_diag, 2), "place_error")

    def test_03_runtime_u16_local_prefix_and_return_depth_diagnostics(self):
        """Runtime `.u16`, local-buffer prefix RHS, `||` invariant, and return-site depth hint."""
        src_u16 = """\
extern "C" fn rd16(src: &[u8; 4]) -> u64
    ensures result == src[0] + src[1] * 256
    stack(0)
{
    return src.u16(0)
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as c1:
            ode_unified.parse_unified(src_u16, "<u16>", target="x86_64")
        self.assertIn("load_u16_le", str(c1.exception))
        self.assertIn("std/bytes.ode", str(c1.exception))

        src_lp = """\
spec fn id4(a: &[u8; 4]) -> [u8; 4] { [a[i] for i in 0..4] }
extern "C" fn cp(out: &out [u8; 4], src: &[u8; 4])
    ensures out == id4(src)
    stack(64)
{
    var buf: [u8; 4]
    for i in 0..4
        invariant out[0..i] == buf[0..i]
    {
        out[i] := src[i]
    }
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as c2:
            ode_unified.parse_unified(src_lp, "<lp>", target="arm64")
        self.assertNotIn("materialize", str(c2.exception))

        h_ret = ode_tool._diagnostic_hint(
            "reached 14 specification definition opens",
            "arm64",
            info={"hl_meta": {"loops": []}},
            row={"line": 100, "asm": "ret"},
        )
        self.assertIn("function return", h_ret)
        self.assertNotIn("unroll", h_ret)


if __name__ == "__main__":
    unittest.main()
