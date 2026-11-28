#!/usr/bin/env pypy3
"""Protocol & diagnostic consistency guards between `Core.lean`, `prove.py`, and `ode_tool.py`.

Prevents stringly-typed drift:
  1. Every `need "<kind>"` emitted by `proof-core/Core.lean` is in `prove.NEED_KINDS`.
  2. Every prefix in `prove.SPEC_LOCAL_REFUSALS` appears verbatim in `proof-core/Core.lean`.
  3. `prove.parse_reply()` parses every protocol message kind and rejects unknown `need` tags.
  4. `_diagnostic_hint()` and compiler messages never recommend syntax rejected by `ode_unified.py`
     (such as boolean `ensures` range clauses on helper functions).
"""
import os
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "proof-core"), str(ROOT / "lang")]

import prove  # noqa: E402
import ode_tool  # noqa: E402


class TestProveProtocolAndHints(unittest.TestCase):
    def test_core_lean_need_kinds_match_prove_vocabulary(self):
        core = (ROOT / "proof-core" / "Core.lean").read_text(encoding="utf-8")
        lean_needs = set(re.findall(r'\bneed\s+"([a-z_]+)"', core))
        lean_needs.update(re.findall(r's!"need\s+([a-z_]+)\\n', core))
        # `need what` is parameterized over `"entail"` and `"same"` at call sites.
        lean_needs.update(re.findall(r'\bproveEntail\s+"([a-z_]+)"', core))
        self.assertTrue(lean_needs, "failed to extract `need` kinds from Core.lean")
        missing = lean_needs - set(prove.NEED_KINDS)
        self.assertEqual(missing, set(), f"Core.lean emits need kind(s) missing from prove.NEED_KINDS: {missing}")

    def test_spec_local_refusals_exist_in_core_lean(self):
        core = (ROOT / "proof-core" / "Core.lean").read_text(encoding="utf-8")
        for pref in prove.SPEC_LOCAL_REFUSALS:
            self.assertTrue(pref.startswith("refused: "), pref)
            body = pref[len("refused: "):]
            self.assertTrue(
                f'refuse "{body}' in core,
                f"SPEC_LOCAL_REFUSALS entry `{pref}` not found as `refuse \"{body}...` in Core.lean",
            )

    def test_parse_reply_structured_and_exhaustive(self):
        r_ok = prove.parse_reply("shown\n")
        self.assertTrue(r_ok.is_shown)
        self.assertFalse(r_ok.is_refused)
        self.assertFalse(r_ok.is_need())

        r_loc = prove.parse_reply("refused: two uses of a definition with other things\nin foo\n")
        self.assertTrue(r_loc.is_refused)
        self.assertTrue(r_loc.is_spec_local)

        r_fat = prove.parse_reply("refused: a read of a run given only to write\nin foo\n")
        self.assertTrue(r_fat.is_refused)
        self.assertFalse(r_fat.is_spec_local)

        r_spec = prove.parse_reply(
            "need spec\nc 4\no 1\nh 2\ny 0 1\np 0 3 1 3\n"
            "m goal value f0 3\nd 0 f1 1 0 1 1\nd 3 f0 1 0 1 0\n"
        )
        self.assertTrue(r_spec.is_need("spec"))
        self.assertEqual(r_spec.count, 4)
        self.assertEqual(r_spec.opened, 1)
        self.assertEqual(r_spec.held, 2)
        self.assertEqual(r_spec.carry_ks, (0, 1))
        self.assertEqual(r_spec.same_pairs, ((0, 3), (1, 3)))
        self.assertEqual(len(r_spec.spec_meta), 2)

        r_held = prove.parse_reply("need held\nc 3\nm 0 2\n")
        self.assertTrue(r_held.is_need("held"))
        self.assertEqual(r_held.count, 3)
        self.assertEqual(r_held.held_matches, (0, 2))

        r_ent = prove.parse_reply("need entail\nat 44\nf 0 1\ng 1 -1\n")
        self.assertTrue(r_ent.is_need("entail"))
        self.assertEqual(r_ent.at_pc, 44)
        self.assertEqual(r_ent.raw_facts, ("0 1",))
        self.assertEqual(r_ent.raw_goals, ("1 -1",))

        with self.assertRaises(SystemExit):
            prove.parse_reply("need nonexistent_protocol_tag\n")

    def test_diagnostic_hints_never_recommend_rejected_syntax(self):
        # Verify `_diagnostic_hint` never emits stale advice recommending boolean `ensures` ranges
        # (rejected by `ode_unified.py`) or `exact '-'` underflow advice for prologue `sub sp/rsp`.
        hl_info = {"hl_meta": {"var_map": []}}
        for reason in ("need entail", "need below", "need compare", "need spec", "need know"):
            for asm in ("add rax, r10", "sub sp, sp, 80", "sub rsp, 64", "sub r8, r9", "lea r10, [rdi + r10]", "ret"):
                h = ode_tool._diagnostic_hint(reason, "x86_64", info=hl_info, row={"line": 10, "asm": asm}) or ""
                self.assertNotIn("`ensures` range", h, f"stale hint on ({reason}, {asm}): {h}")
                self.assertNotIn("range `ensures`)", h.replace("not range `ensures`)", ""), f"stale hint: {h}")
                if reason == "need entail" and asm in ("sub sp, sp, 80", "sub rsp, 64"):
                    self.assertIn("stack", h.lower())
                    self.assertNotIn("subtrahend", h.lower())


if __name__ == "__main__":
    unittest.main()
