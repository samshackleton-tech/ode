#!/usr/bin/env python3
"""Causal tests for Commit 211 (Ode Crucible Run 8 Steps 4-8 fixes).

Tests MUST fail (RED) on parent `13ffb991` and pass (GREEN) on head on both
`x86_64` and `arm64` with `ODE_PROOF_CACHE=0`.
"""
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


def test_1_triage_missing_path_raises_and_sibling_artifacts_scanned():
    """Step 4: `triage_run` fails loudly on nonexistent paths and scans sibling artifacts."""
    missing = pathlib.Path("/tmp/definitely_missing_crucible8_results_xyz.json")
    raised = False
    try:
        crucible.triage_run(missing)
    except FileNotFoundError:
        raised = True
    assert raised, "triage_run silently ignored a missing path instead of raising FileNotFoundError"

    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td)
        (p / "results-demo.json").write_text(
            '{"total_cost_usd": 1.25, "strict_passes": 1, "verify2_passes": 1, "native_passes": 1, '
            '"failure_categories": {"arith_need_entail": 1}, "cells": [{"task": "t", "model": "openai/m", '
            '"target": "x86_64", "arm": "exp_selfload", "strict_pass": true, "total_cost_usd": 1.25, '
            '"rounds_used": 2, "total_api_s": 10.0, "total_tool_s": 2.0}]}',
            encoding="utf-8",
        )
        (p / "t__m__x86_64__exp_selfload.json").write_text(
            '{"cell_id": "t__m__x86_64__exp_selfload", "strict_pass": true, "total_cost_usd": 1.25, '
            '"total_api_s": 10.0, "total_tool_s": 2.0, "experience_loads": [{"round": 1}], '
            '"rounds": [{"round": 1, "category": "arith_need_entail"}, {"round": 2, "category": "passed"}]}',
            encoding="utf-8",
        )
        (p / "t__m__x86_64__exp_selfload.r1.ode").write_text(
            'use lib = "dceys34uzxyjaytebhxmsgfophp5qaxu6twyqbr7lkoy7jyez3aq"\n',
            encoding="utf-8",
        )
        s = crucible.triage_run(p / "results-demo.json")
        assert s["cells"][0]["loads"] == 1, f"expected loads=1 from sibling cell json, got {s['cells'][0]}"
        assert s["use_hashes"].get("dceys34uzxyjaytebhxmsgfophp5qaxu6twyqbr7lkoy7jyez3aq") == 1, s["use_hashes"]
    print("PASS test_1_triage_missing_path_raises_and_sibling_artifacts_scanned")


def test_2_prove_preserves_inner_blocker_and_open_eq_both_isas():
    """Step 7: prover preserves real inner `below`/`compare` blocker (e.g. `i + 1 < n`) over dead-end entry-call churn,
    and still dual-verifies `t open_eq` proofs on both x86_64 and arm64."""
    # Reproduces Crucible 8 `zstd_compressed_block` `block_length:521` where `run_step` tests `i + 1 < n`
    # before checking `fs > 10`: parent `prove.py` discarded `i + 1 < n` and reported `init_st(...) <= 10` instead!
    bad_order = """\
def init_st(x) { if x < 5 then x + 1 else x + 2 }
def step_inner(fs, nl) {
    if fs > 10 then 0 else 1 + nl
}
def run_sd(i, n, fs, sd) {
    if sd == 0 then 99
    else run_rec(i + 1, n, fs)
}
def run_step(i, n, fs) {
    run_sd(i, n, fs, step_inner(fs, if i + 1 < n then 1 else 0))
}
def run_rec(i, n, fs) {
    if i >= n then 0
    else run_step(i, n, fs)
}
def top_len(x, n) {
    if n == 0 then 0 else run_rec(0, n, init_st(x))
}

fn calc_len(x: number, n: number) -> u64
    requires x <= 20, n <= 16
    returns top_len(x, n) below 100
    trace depends on x, n
    stack 0
{
    if n == 0 { return 0 }
    var fs: u64 := x + 2
    if x < 5 { fs := x + 1 }
    join maintains fs <= 22, fs == init_st(x)
    var i: u64 := 0
    while i < n
        maintains i <= n, fs <= 22
        maintains top_len(x, n) == run_rec(i, n, fs)
        decreases n - i
    {
        if fs > 10 { return 99 }
        i += 1
    }
    return 0
}
"""
    os.environ["ODE_PROOF_CACHE"] = "0"
    with tempfile.TemporaryDirectory() as td:
        fp = pathlib.Path(td) / "bad_order.ode"
        fp.write_text(bad_order, encoding="utf-8")
        res = ode_tool.run_check(str(fp), target="x86_64")
        diag = res.get("diagnostic") or ""
        assert res.get("verdict") != "shown"
        assert "init_st" not in diag, f"diagnostic leaked dead-end init_st instead of real `i + 1 < n` blocker:\n{diag}"
        assert "+ 1 >= " in diag and "(n)" in diag, f"diagnostic missed real `i + 1 < n` blocker:\n{diag}"

        # Also verify the fixed order passes dual verification on BOTH ISAs with ODE_PROOF_CACHE=0!
        good_order = bad_order.replace(
            "        if fs > 10 { return 99 }",
            "        if i + 1 < n { if fs > 10 { return 99 } } else { if fs > 10 { return 99 } }",
        )
        fp2 = pathlib.Path(td) / "good_order.ode"
        fp2.write_text(good_order, encoding="utf-8")
        env = dict(os.environ, ODE_PROOF_CACHE="0")
        for tgt in ("x86_64", "arm64"):
            out_o = pathlib.Path(td) / f"go_{tgt}.o"
            out_p = pathlib.Path(td) / f"go_{tgt}.proof"
            r = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "pack", str(fp2),
                 "--fn", "calc_len", "--target", tgt, "--c-abi",
                 "--out", str(out_o), "--proof", str(out_p), "--verifier", "both", "--json"],
                env=env, capture_output=True, text=True,
            )
            assert r.returncode == 0, f"{tgt} pack failed:\n{r.stdout}\n{r.stderr}"
            d = json.loads(r.stdout)
            assert d.get("verdict") == "shown"
            assert d["verifiers"]["odeverify"]["ok"] and d["verifiers"]["verify2"]["ok"]
    print("PASS test_2_prove_preserves_inner_blocker_and_open_eq_both_isas")


def test_3_matching_spec_comparisons_demotes_dense_lookup_tables_and_truncates():
    """Step 8: `_matching_spec_comparisons` ranks real control-flow ifs ahead of dense lookup tables and truncates."""
    spec_text = """\
def tbl_q0(st) { (if st < 8 then (if st < 4 then (if st < 2 then (if st < 1 then 10 else 20) else (if st < 3 then 30 else 40)) else (if st < 6 then (if st < 5 then 50 else 60) else (if st < 7 then 70 else 80))) else 90) }
def tbl_q1(st) { (if st < 8 then (if st < 4 then (if st < 2 then (if st < 1 then 11 else 21) else (if st < 3 then 31 else 41)) else (if st < 6 then (if st < 5 then 51 else 61) else (if st < 7 then 71 else 81))) else 91) }
def tbl_q2(st) { (if st < 8 then (if st < 4 then (if st < 2 then (if st < 1 then 12 else 22) else (if st < 3 then 32 else 42)) else (if st < 6 then (if st < 5 then 52 else 62) else (if st < 7 then 72 else 82))) else 92) }
def lit_ok(src, sn) {
    if lit_type(src, sn) > 1 then 0
    else tbl_q0(src[0]) + tbl_q1(src[0]) + tbl_q2(src[0])
}
"""
    hits = ode_tool._matching_spec_comparisons(spec_text, [[1, -1]], None)
    assert hits, "expected at least one match"
    assert any("def lit_ok:" in h for h in hits), f"real control-flow def lit_ok was drowned out by lookup tables: {hits}"
    assert "def lit_ok:" in hits[0], f"def lit_ok should rank first ahead of dense lookup tables: {hits}"
    for h in hits:
        assert len(h) <= 140, f"matched spec line was not truncated ({len(h)} chars): {h}"
    print("PASS test_3_matching_spec_comparisons_demotes_dense_lookup_tables_and_truncates")


def test_4_local_buf_unroll_hint_only_lists_enclosing_loop():
    """Step 8: `_local_buf_unroll_hint` reports only loops enclosing the failing line, not every loop in the fn."""
    info = {
        "hl_meta": {
            "var_map": [("payload", "buf[256]", "[sp+0]", "")],
            "loops": [
                {"line": 20, "end_line": 30, "kind": "for"},
                {"line": 50, "end_line": 65, "kind": "while"},
                {"line": 100, "end_line": 120, "kind": "for"},
            ],
        }
    }
    row = {"line": 55, "src": "let b := payload[p]"}
    hint = ode_tool._local_buf_unroll_hint(info, row)
    assert hint is not None
    assert "line 50" in hint, hint
    assert "20" not in hint and "100" not in hint, f"listed non-enclosing loops: {hint}"
    print("PASS test_4_local_buf_unroll_hint_only_lists_enclosing_loop")


def test_5_helper_def_mismatch_hint_ignores_later_callees():
    """Step 8: `_local_wrapper_def_hint` does not blame callees located strictly after the failing pc."""
    spec_text = """\
def target_spec(n) { n + 1 }
def other_spec(n) { n + 2 }
"""
    contracts = {
        "entry": {"returns": ("call", "target_spec", [("name", "n")])},
        "later_helper": {"returns": ("call", "other_spec", [("name", "n")])},
    }
    info = {
        "line_map": [
            {"pc": 0x10, "asm": "cmp rdi, 8", "line": 10},
            {"pc": 0x90, "asm": "call CALL(later_helper)", "line": 80},
        ]
    }
    row_before = {"pc": 0x10, "line": 10}
    row_after = {"pc": 0xA0, "line": 90}
    h_before = ode_tool._local_wrapper_def_hint(info, contracts["entry"], contracts, spec_text, row=row_before)
    h_after = ode_tool._local_wrapper_def_hint(info, contracts["entry"], contracts, spec_text, row=row_after)
    assert h_before is None, f"falsely blamed later callee at pc 0x10: {h_before}"
    assert h_after is not None and "later_helper" in h_after, f"missed reached callee at pc 0xA0: {h_after}"
    print("PASS test_5_helper_def_mismatch_hint_ignores_later_callees")


def test_6_maintains_neq_and_inline_const_param_diagnostics_clear():
    """Step 8: `maintains !=` suggests `== 0`/`>= 1` for 0/1 flags; `inline fn const k` shows `const k: number`."""
    src_neq = """\
def flag(x) { if x == 0 then 0 else 1 }
fn f(x: number) -> u64
    requires x <= 10
    returns flag(x) below 2
    trace depends on x
    stack 0
{
    var y: u64 := 0
    for i in 0..2
        maintains flag(x) != 1
    { y := 0 }
    return y
}
"""
    with tempfile.TemporaryDirectory() as td:
        fp = pathlib.Path(td) / "neq.ode"
        fp.write_text(src_neq, encoding="utf-8")
        r = subprocess.run(
            [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "check", str(fp), "--target", "x86_64"],
            capture_output=True, text=True,
        )
        msg_neq = r.stdout + "\n" + r.stderr
    assert "== 0" in msg_neq and ">= 1" in msg_neq, f"maintains != error missing 0/1 flag guidance: {msg_neq}"

    src_inl = """\
inline fn rol(x: u64, const k) {
    x := x << k
}
fn f(x: u64) -> u64
    returns x
    stack 0
{
    return x
}
"""
    with tempfile.TemporaryDirectory() as td:
        fp2 = pathlib.Path(td) / "inl.ode"
        fp2.write_text(src_inl, encoding="utf-8")
        r2 = subprocess.run(
            [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "check", str(fp2), "--target", "x86_64"],
            capture_output=True, text=True,
        )
        msg_inl = r2.stdout + "\n" + r2.stderr
    assert "const k: number" in msg_inl, f"inline fn const param error missing example `const k: number`: {msg_inl}"
    print("PASS test_6_maintains_neq_and_inline_const_param_diagnostics_clear")


def test_7_early_return_branch_order_hint_on_need_compare():
    """Step 8: early return with `need compare` on a spec `if` gives branch-order guidance in `early-return check`."""
    src = """\
def scan(a, b, k) {
    if k >= 4 then 0
    else if a == 0 then (if b > 10 then 0 else scan(a, b, k + 1))
    else if a == 1 then (if b > 10 then 0 else scan(a, b, k + 1))
    else 0
}
fn run_scan(a: number, b: number) -> u64
    requires a <= 3, b <= 20
    returns scan(a, b, 0) below 2
    trace depends on a, b
    stack 0
{
    var k: u64 := 0
    while k < 4
        maintains k <= 4, scan(a, b, 0) == scan(a, b, k)
        decreases 4 - k
    {
        if b > 10 { return 0 }
        if a == 0 { k += 1 }
        else if a == 1 { k += 1 }
        else { return 0 }
    }
    return 0
}
"""
    os.environ["ODE_PROOF_CACHE"] = "0"
    with tempfile.TemporaryDirectory() as td:
        fp = pathlib.Path(td) / "early_cmp.ode"
        fp.write_text(src, encoding="utf-8")
        res = ode_tool.run_check(str(fp), target="x86_64")
        diag = res.get("diagnostic") or ""
        assert res.get("verdict") != "shown", "expected refusal on branch-order mismatch"
        assert "branch on the matching specification condition first" in diag, (
            f"early return diagnostic missing branch-order guidance in early-return check:\n{diag}"
        )
    print("PASS test_7_early_return_branch_order_hint_on_need_compare")


if __name__ == "__main__":
    test_1_triage_missing_path_raises_and_sibling_artifacts_scanned()
    test_2_prove_preserves_inner_blocker_and_open_eq_both_isas()
    test_3_matching_spec_comparisons_demotes_dense_lookup_tables_and_truncates()
    test_4_local_buf_unroll_hint_only_lists_enclosing_loop()
    test_5_helper_def_mismatch_hint_ignores_later_callees()
    test_6_maintains_neq_and_inline_const_param_diagnostics_clear()
    test_7_early_return_branch_order_hint_on_need_compare()
    print("ALL_7_C211_CAUSAL_TESTS_PASS")
