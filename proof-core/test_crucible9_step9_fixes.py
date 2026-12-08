#!/usr/bin/env python3
"""Causal regression tests for Crucible 9 Step 9 fixes:
1. `Advice.lean` + `prove.py` `samebyte` unification for constant vs symbolic
   byte indices (`k[i]` loaded before `if i == 0` / `if i == 31` vs spec `k[0]`/`k[31]`).
2. `prove.py` decision-depth `goal_churn` tracking (long Farkas `r`/`p`/`s`
   spikes inside a speculative probe cannot poison `goal_churn` on advancing steps)
   and duplicate-`ask` elimination on matched `t held` steps.
3. `advice/estimate.py` `trace_memory` clean fault message when a tail-call
   targets an unknown string symbol (`pc` is `str`, not `int`).
4. `lang/ode_tool.py` `after_the_declarations` missing-file guard.
5. `paper/EXPERIMENTS/tasks/zstd_frame_decode.json` XXH64 helper prompt cleanup.
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "lang"), os.path.join(ROOT, "advice")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import estimate
import ode_audit
import prove

_SAMEBYTE_ODE = """
def clamp_byte(k, i) {
    if i == 0 then (k[0] / 8) * 8
    else if i == 31 then (k[31] % 64) + 64
    else k[i]
}

def clamp_bit(k, t) {
    (clamp_byte(k, t / 8) / (if t % 8 == 0 then 1 else if t % 8 == 1 then 2 else 8)) % 2
}

fn clamp_bit_fn(k: 32 bytes, t: u64) -> u64
    requires t <= 254
    returns clamp_bit(k, t) below 2
    trace depends on t
{
    let i: u64 := t >> 3
    let j: u64 := t & 7
    var b: u64 := k[i]
    if i == 0 { b := (b >> 3) << 3 }
    else if i == 31 { b := (b & 63) + 64 }
    if j == 0 { return b & 1 }
    if j == 1 { return (b >> 1) & 1 }
    return (b >> 3) & 1
}
"""

_SAMEBYTE_BAD_ODE = _SAMEBYTE_ODE.replace("if i == 0 then (k[0] / 8) * 8", "if i == 0 then (k[1] / 8) * 8")


class TestCrucible9Step9Fixes(unittest.TestCase):
    def test_01_samebyte_const_vs_sym_load_dual_isa(self):
        with tempfile.TemporaryDirectory() as td:
            good = os.path.join(td, "good.ode")
            bad = os.path.join(td, "bad.ode")
            with open(good, "w", encoding="utf-8") as f:
                f.write(_SAMEBYTE_ODE)
            with open(bad, "w", encoding="utf-8") as f:
                f.write(_SAMEBYTE_BAD_ODE)
            for tgt in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    good, None, os.path.join(td, f"g_{tgt}.o"), os.path.join(td, f"g_{tgt}.proof"),
                    fn_name="clamp_bit_fn", target=tgt, c_abi=True, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{tgt} failed: {res}")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                self.assertTrue(res["verifiers"]["verify2"]["ok"])
            # Soundness check: mismatched constant index k[1] under i == 0 MUST be refused!
            with self.assertRaises((Exception, SystemExit)):
                ode_audit.pack_verified(
                    bad, None, os.path.join(td, "b.o"), os.path.join(td, "b.proof"),
                    fn_name="clamp_bit_fn", target="x86_64", c_abi=True, verifier="both",
                )

    def test_02_goal_churn_counts_decisions_not_farkas_rows(self):
        p = prove.Prover("dummy.statement", ["for f"], "/tmp/dummy.proof", max_churn=4)
        replies = iter(["need spec"] * 12)
        class _FakeSess:
            def ask(self, _proof):
                return next(replies)
            def close(self):
                pass
        p.session = _FakeSess()
        # Spike with 40 raw `r ` lines + 1 `q` (only 2 decisions: `t held 0` + `q`)
        spike = ["t open 0", "t held 0"] + [f"r {i}" for i in range(40)] + ["q"]
        p.ask(spike)
        self.assertEqual(p.max_step_depth, 3)
        self.assertEqual(p.goal_churn, 0)
        # Advancing by decision tokens (`t held 1`, `t held 2`, `t held 3`) MUST keep resetting churn
        # even though raw len(proof) = 4..6 is far below len(spike) = 43!
        for k in range(1, 6):
            p.ask(["t open 0"] + [f"t held {j}" for j in range(k + 2)])
            self.assertEqual(p.goal_churn, 0, f"churn poisoned at k={k}")

    def test_03_trace_memory_str_pc_no_crash(self):
        # Checking only the caller of a tail-call (`--fn caller`) must print a clean
        # refusal/fault (no `ValueError: Unknown format code 'x'` crash in estimate.py).
        src = (
            "fn callee(x: u64) -> u64\n"
            "    returns x\n"
            "    trace depends on x\n"
            "{ return x }\n"
            "fn caller(x: u64) -> u64\n"
            "    returns x\n"
            "    trace depends on x\n"
            "{ return callee(x) }\n"
        )
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "tail.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            r = subprocess.run(
                [sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"),
                 "check", p, "--fn", "caller", "--target", "x86_64"],
                capture_output=True, text=True,
            )
            out = r.stdout + r.stderr
            self.assertNotEqual(r.returncode, 0)
            self.assertNotIn("Unknown format code", out)
            self.assertIn("callee", out)

    def test_04_after_the_declarations_missing_file_no_crash(self):
        r = subprocess.run(
            [sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"),
             "pack", "/tmp/does_not_exist_999999.ode", "--fn", "f", "--target", "x86_64",
             "--out", "/tmp/no.o", "--proof", "/tmp/no.proof"],
            capture_output=True, text=True,
        )
        self.assertNotEqual(r.returncode, 0)
        self.assertNotIn("Traceback", r.stdout + r.stderr)

    def test_05_zstd_frame_decode_json_prompt_clean(self):
        p = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks", "zstd_frame_decode.json")
        with open(p, "r", encoding="utf-8") as f:
            doc = json.load(f)
        summary = doc["task_summary"]
        for fn_name in ("mul64_mod", "xxh64_round_fn", "xxh64_merge_fn", "xxh64_avalanche_fn"):
            self.assertIn(fn_name, summary)
        self.assertNotIn("zstd_xxh64_low32_256", summary)


if __name__ == "__main__":
    unittest.main()
