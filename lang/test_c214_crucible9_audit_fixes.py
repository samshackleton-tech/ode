#!/usr/bin/env python3
"""Causal tests for Commit 214 (Crucible 9 Steps 1-2 zero-history audit fixes).

Tests MUST fail (RED) on parent `bb03dbc1` and pass (GREEN) on head on both
`x86_64` and `arm64` with `ODE_PROOF_CACHE=0`.
"""
import inspect
import json
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "proof-core"))
sys.path.insert(0, str(ROOT / "core"))
sys.path.insert(0, str(ROOT / "paper" / "EXPERIMENTS"))

import crucible
import hl_inline
import ode_tool
import prove


def test_1_triage_non_results_named_summary_json_not_misclassified():
    """Bug #2 (bugs_gpt62sol / wirth_2a): a summary JSON named `summary.json` in an empty dir
    must NOT be mistaken for a sibling cell artifact; parity mismatches must be reported."""
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td)
        summary_file = p / "summary.json"
        summary_file.write_text(
            json.dumps({
                "total_cost_usd": 0.5,
                "strict_passes": 1,
                "verify2_passes": 0,
                "native_passes": 1,
                "failure_categories": {},
                "cells": [{
                    "task": "demo",
                    "model": "openai/m",
                    "target": "x86_64",
                    "arm": "exp_prompt",
                    "strict_pass": True,
                    "verify2_pass": False,
                    "total_cost_usd": 0.5,
                    "rounds_used": 1,
                    "total_api_s": 5.0,
                    "total_tool_s": 1.0,
                }],
            }),
            encoding="utf-8",
        )
        # Also drop another non-cell JSON beside it (no "rounds" key).
        (p / "metadata.json").write_text('{"note": "other"}', encoding="utf-8")
        s = crucible.triage_run(summary_file)
        assert len(s["cells"]) == 1, f"expected 1 cell from summary.json, got {s['cells']}"
        assert len(s["parity_mismatches"]) == 1, f"parity mismatch dropped: {s}"
        assert s["results_strict_passes"] == 1
    print("PASS test_1_triage_non_results_named_summary_json_not_misclassified")


def test_2_prove_open_first_hold_consumed_and_open_eq_bounded():
    """Bug #1A & #1B (bugs_gpt62sol + bugs_sonnet55): in `opened >= 1` inner `held` loop,
    consuming `open_first_hold` resets it to False so later holdable obligations can still
    `t hold`, and a non-progressing `t open_eq` cannot loop forever."""
    src = inspect.getsource(prove.Prover.solve)

    # Stubbed Prover exercising exact repro from bugs_gpt62sol:
    # 1) Initial `need spec` (`opened=1, count=1`) -> tries `t open 0`
    # 2) First `need held` (`can_hold=1`): `t hold` stalls downstream (`below` fails), so prover retries with `open_first_hold=True`.
    # 3) On retry: first `need held` emits `t open` (consuming `open_first_hold`), reaching a SECOND `need held` (`can_hold=1`)
    #    where `t hold` succeeds (`shown`) while `t open` fails!
    class StubProver(prove.Prover):
        def __init__(self, mode):
            self.mode = mode
            self.session = None
            self.p = None
            self.runs = 0
            self.max_asks = 200
            self.spec_max_open = 4
            self.spec_budgets = (4,)
            self.fast_fail = False
            self.fast_limit_reasons = set()
            self.hard_refusal = False
            self.wrap_pcs = set()
            self.last = None
            self.last_proof = []
            self.best_last = None
            self.best_last_proof = []
            self.best_last_in_spec = True
            self.first_inner_arith_fail = None
            self.furthest_root = 0
            self.spec_fuel_hit = False
            self.spec_fuel_proof = []
            self.held_fallback_left = 2
            self.hold_fallback_left = 16
            self.calls = []

        def ask(self, proof):
            self.runs += 1
            self.calls.append(list(proof))
            if self.mode == "open_first_hold":
                if proof == []:
                    return "need spec\nc 1\no 1\nh 0\ns 0 0 1 0 1\n"
                if proof == ["t open 0"]:
                    return "need held\nc 0\nm\ne\nh 1\n"
                if proof == ["t open 0", "t hold"]:
                    # Unprovable `below` forces retry with open_first_hold=True
                    return "need below\ng 0 1\n"
                if proof == ["t open 0", "t open"]:
                    # Second holdable obligation!
                    return "need held\nc 0\nm\ne\nh 1\n"
                if proof == ["t open 0", "t open", "t hold"]:
                    return "shown\n"
                if proof == ["t open 0", "t open", "t open"]:
                    return "need below\ng 0 1\n"
                return "refused\n"
            elif self.mode == "open_eq_loop":
                if proof == []:
                    return "need spec\nc 1\no 1\nh 0\ns 0 0 1 0 1\n"
                if proof == ["t open 0"]:
                    return "need held\nc 0\nm\ne 0\nh 1\n"
                if proof == ["t open 0", "t open_eq 0"]:
                    # Suppose `open_eq 0` does not clear `e 0`, but `t hold` closes it!
                    return "need held\nc 0\nm\ne 0\nh 1\n"
                if proof == ["t open 0", "t open_eq 0", "t hold"]:
                    return "shown\n"
                return "need below\ng 0 1\n"
            raise AssertionError(self.mode)

    p1 = StubProver("open_first_hold")
    res1 = p1.solve([])
    assert res1 == ["t open 0", "t open", "t hold"], (
        f"open_first_hold persisted and suppressed later `t hold`: res={res1}, calls={p1.calls}"
    )

    p2 = StubProver("open_eq_loop")
    res2 = p2.solve([])
    assert res2 == ["t open 0", "t open_eq 0", "t hold"], (
        f"non-progressing `t open_eq 0` looped instead of falling through: res={res2}, calls={p2.calls[:6]}"
    )
    print("PASS test_2_prove_open_first_hold_consumed_and_open_eq_bounded")


def test_3_prove_inner_arith_fail_does_not_suppress_spec_fuel_hit():
    """Bug #1C (bugs_sonnet55 + wirth_2a): recording `first_inner_arith_fail` must NOT bypass
    `self.spec_fuel_hit = True` propagation when `opened == 0` exhausts its budgets."""
    class FuelStubProver(prove.Prover):
        def __init__(self):
            self.session = None
            self.p = None
            self.runs = 0
            self.max_asks = 200
            self.spec_max_open = 2
            self.spec_budgets = (2,)
            self.fast_fail = True
            self.fast_limit_reasons = set()
            self.hard_refusal = False
            self.wrap_pcs = set()
            self.last = None
            self.last_proof = []
            self.best_last = None
            self.best_last_proof = []
            self.best_last_in_spec = True
            self.first_inner_arith_fail = None
            self.furthest_root = 0
            self.spec_fuel_hit = False
            self.spec_fuel_proof = []
            self.held_fallback_left = 2
            self.hold_fallback_left = 16

        def ask(self, proof):
            self.runs += 1
            if proof == []:
                return "need spec\nc 2\no 0\nh 0\ns 0 0 1 0 1\ns 1 0 1 0 1\n"
            if proof == ["t open 0"]:
                # Triggers `opened == 1` inner loop where `t open 0` hits `need below` (records first_inner_arith_fail)
                return "need spec\nc 1\no 1\nh 0\ns 0 0 1 0 1\n"
            if proof == ["t open 0", "t open 0"]:
                return "need below\ng 0 1\n"
            if proof == ["t open 1"]:
                # Triggers spec_fuel_hit (`opened == 2 >= spec_max_open == 2`)!
                return "need spec\nc 1\no 2\nh 0\ns 0 0 1 0 1\n"
            return "need below\ng 0 1\n"

    p = FuelStubProver()
    res = p.solve([])
    assert res is None
    assert p.spec_fuel_hit is True, (
        "first_inner_arith_fail returned early before setting self.spec_fuel_hit = True"
    )
    assert any("spec unfolding limit" in r for r in p.fast_limit_reasons), p.fast_limit_reasons
    assert p.best_last and "need below" in p.best_last, f"primary inner blocker lost: {p.best_last}"
    print("PASS test_3_prove_inner_arith_fail_does_not_suppress_spec_fuel_hit")


def test_4_matching_spec_comparisons_keeps_matched_token_visible():
    """Bug #3A (bugs_gpt62sol): when a matched spec comparison occurs past column 110,
    the displayed snippet must center around the match rather than hiding it."""
    pad = " + ".join(f"arg{i}" for i in range(30))
    spec_text = f"def long_fn(x) {{\n    let s = {pad}; if x == 777 then s else 0\n}}\n"
    out = ode_tool._matching_spec_comparisons(spec_text, [[777, -1]], contract=None)
    assert out, "expected a match for 777"
    assert "777" in out[0], f"matched token `777` was truncated away: {out[0]}"
    assert len(out[0]) <= 145, f"snippet still too long: {len(out[0])}"
    print("PASS test_4_matching_spec_comparisons_keeps_matched_token_visible")


def test_5_local_buf_unroll_hint_does_not_mislabel_non_enclosing_loops():
    """Bug #3B (wirth_2a_delta_gpt62sol): `_local_buf_unroll_hint` must NOT label other loops
    as 'enclosing loop' when `row['line']` lies outside all loops, and `_local_wrapper_def_hint`
    requires `row`."""
    sig = inspect.signature(ode_tool._local_wrapper_def_hint)
    assert sig.parameters["row"].default is inspect.Parameter.empty, (
        f"_local_wrapper_def_hint still has legacy optional default: {sig}"
    )
    info = {
        "hl_meta": {
            "var_map": [("tmp", "buf[64]", "sp+0", "")],
            "loops": [{"line": 40, "end_line": 50}, {"line": 80, "end_line": 90}],
        }
    }
    hint = ode_tool._local_buf_unroll_hint(info, {"line": 15, "src": "let x := tmp[i]"}, is_vec=False)
    assert hint is not None
    assert "enclosing loop" not in hint, f"mislabeled non-enclosing loops as enclosing: {hint}"
    print("PASS test_5_local_buf_unroll_hint_does_not_mislabel_non_enclosing_loops")


def test_6_inline_param_hint_uses_u64_and_quickstart_documents_maintains():
    """Wirth 2A/2B cleanup: `inline fn` error recommends `const k: u64` (not legacy `number`),
    and `docs/QUICKSTART.md` states `maintains` comparison operators and stays <= 3500 words."""
    try:
        hl_inline.parse_hl_inline_params("bad", "k", 1, "test.ode")
        raise AssertionError("expected HLErr")
    except Exception as e:
        msg = str(e)
        assert "const k: u64" in msg, f"inline param hint still teaches legacy `number`: {msg}"
    qs = (ROOT / "docs" / "QUICKSTART.md").read_text(encoding="utf-8")
    words = len(qs.split())
    assert words <= 3500, f"docs/QUICKSTART.md exceeded 3500 words: {words}"
    assert "not `!=`" in qs or "!=`" in qs, "QUICKSTART.md does not document maintains != rule"
    print("PASS test_6_inline_param_hint_uses_u64_and_quickstart_documents_maintains")


if __name__ == "__main__":
    test_1_triage_non_results_named_summary_json_not_misclassified()
    test_2_prove_open_first_hold_consumed_and_open_eq_bounded()
    test_3_prove_inner_arith_fail_does_not_suppress_spec_fuel_hit()
    test_4_matching_spec_comparisons_keeps_matched_token_visible()
    test_5_local_buf_unroll_hint_does_not_mislabel_non_enclosing_loops()
    test_6_inline_param_hint_uses_u64_and_quickstart_documents_maintains()
    print("ALL_C214_TESTS_OK 6/6")
