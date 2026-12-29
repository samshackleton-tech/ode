#!/usr/bin/env python3
"""Unit tests for the Crucible 36 three-arm `[N]Record` elaborator (`parallel`, `soa`, `aos`)."""
import sys
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
for d in (ROOT / "lang", ROOT / "proof-core", HERE):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import ode_canon
import ode_unified
import ode2_type
import rec_array_arms
import tasks as T


class RecArrayArmsTests(unittest.TestCase):
    def test_all_tasks_share_exact_canonical_cid_across_all_three_arms(self):
        for tid, task in T.TASKS.items():
            cids = set()
            for arm in ("parallel", "soa", "aos"):
                src = task["refs"][arm]
                for target in ("x86_64", "arm64"):
                    parsed = ode_unified.parse_unified(
                        src, f"{tid}_{arm}.ode", target=target,
                        root_parser=rec_array_arms.parse_arm(arm),
                    )
                    spec_text, _ = ode_unified.extract_spec(
                        parsed, target_key=target, fn_name=task["fn"], include_calling=False,
                    )
                    cid = ode_canon.canonicalize(spec_text, contract_name=task["fn"])["contract_id"]
                    cids.add(cid)
            self.assertEqual(len(cids), 1, (tid, cids))

    def test_parallel_arm_refuses_rec_array(self):
        src = T.TASKS["zstd_ranks"]["refs"]["soa"]
        with self.assertRaisesRegex(ode_unified.UnifiedErr, "SoA"):
            ode_unified.parse_unified(src, "bad.ode", target="x86_64", root_parser=rec_array_arms.parse_arm("parallel"))

    def test_neutralize_diag(self):
        self.assertEqual(rec_array_arms.neutralize_diag("run `tab__start` failed", "soa"), "run `tab.start` failed")
        self.assertEqual(rec_array_arms.neutralize_diag("run `tab__aos` failed", "aos"), "run `tab` failed")
        self.assertEqual(rec_array_arms.neutralize_diag("run `starts` failed", "parallel"), "run `starts` failed")


if __name__ == "__main__":
    unittest.main()
