#!/usr/bin/env python3
"""Causal tests for Commit 216 (Ode Crucible Run 9 Steps 4-8 fixes).

Tests MUST fail (RED) on parent `8279ec90` and pass (GREEN) on head on both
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

import hl_ast
import ode_tool
import prove


def test_1_prove_gaveup_saves_deepest_proof_not_empty():
    """Step 7 (x25519 sol R4 bug): when `Prover.ask` raises `GaveUp` on budget exhaustion
    before any branch called `fail()`, `prove.py` must save the deepest proof prefix reached
    rather than writing an empty `.proof` prefix that makes `--locate` blame instruction 0."""
    # Real end-to-end `GaveUp` via low `ODE_PROVE_MAX_ASKS=3`:
    # function has an easy first `add` (proves in 1 ask) and a later obligation;
    # the saved diagnostic must NOT blame the easy first `add` (`let x := a + b`).
    src = """\
def f(a, b, c) { a + b + c }

fn easy_then_busy(a: u64, b: u64, c: u64) -> u64
    requires a <= 100, b <= 100, c <= 100
    returns f(a, b, c) below 301
    trace depends on a, b, c
    stack 0
{
    let x := a + b
    let y := x + c
    if a == 1 { return y }
    if a == 2 { return y }
    if a == 3 { return y }
    if a == 4 { return y }
    if a == 5 { return y }
    return y
}
"""
    with tempfile.TemporaryDirectory() as td:
        fp = pathlib.Path(td) / "gup.ode"
        fp.write_text(src, encoding="utf-8")
        env = dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_MAX_ASKS="3")
        r = subprocess.run(
            [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "check", str(fp), "--target", "x86_64"],
            env=env, capture_output=True, text=True,
        )
        out = r.stdout + r.stderr
        assert "let x := a + b" not in out, (
            f"GaveUp wrote empty proof and blamed first solved line `let x := a + b`:\n{out}"
        )
    print("PASS test_1_prove_gaveup_saves_deepest_proof_not_empty")


def test_2_multiline_join_maintains_with_var_named_b_compiles_and_verifies_both_isas():
    """Step 7 (x25519 sol arm64 R5 bug): `instruction_word` must NOT classify `b == ...` or
    `b < ...` in a multi-line `join maintains` as an AArch64 `b` assembly instruction."""
    assert hl_ast.instruction_word("b == spec.fold2_w(x0, x1),") is None, (
        "instruction_word misclassified `b == ...` as AArch64 branch instruction `b`"
    )
    assert hl_ast.instruction_word("b < 2251799813685248,") is None, (
        "instruction_word misclassified `b < ...` as AArch64 branch instruction `b`"
    )
    # Real `b label` must STILL be recognized as an instruction!
    assert hl_ast.instruction_word("b done_lbl") == "b"

    src = """\
def sum2(x, y) { x + y }

fn add_join(x: u64, y: u64) -> u64
    requires x <= 1000, y <= 1000
    returns sum2(x, y) below 2001
    trace depends on x, y
    stack 0
{
    var a: u64 := x
    var b: u64 := y
    if x < 500 {
        a := x
        b := y
    }
    join maintains a == x,
                   b == y,
                   b < 2000,
                   a <= 1000
    return a + b
}
"""
    env = dict(os.environ, ODE_PROOF_CACHE="0")
    with tempfile.TemporaryDirectory() as td:
        fp = pathlib.Path(td) / "join_b.ode"
        fp.write_text(src, encoding="utf-8")
        for tgt in ("x86_64", "arm64"):
            out_o = pathlib.Path(td) / f"jb_{tgt}.o"
            out_p = pathlib.Path(td) / f"jb_{tgt}.proof"
            r = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "pack", str(fp),
                 "--fn", "add_join", "--target", tgt, "--c-abi",
                 "--out", str(out_o), "--proof", str(out_p), "--verifier", "both", "--json"],
                env=env, capture_output=True, text=True,
            )
            assert r.returncode == 0, f"{tgt} pack failed:\n{r.stdout}\n{r.stderr}"
            d = json.loads(r.stdout)
            assert d.get("verdict") == "shown"
            assert d["verifiers"]["odeverify"]["ok"] and d["verifiers"]["verify2"]["ok"]
    print("PASS test_2_multiline_join_maintains_with_var_named_b_compiles_and_verifies_both_isas")


def test_3_stack_decl_with_type_colon_in_body_gives_clear_error():
    """Step 8 (zstd_frame_decode astra arm64 R5): `stack(arm64) src: sn bytes` inside a
    function body must explain that grouped `stack(...)` omits `: type` inside bodies."""
    src = """\
fn f(src: sn bytes, sn: u64) -> u64
    requires sn <= 64
    returns sn below 65
    trace depends on sn
    stack 64
{
    stack(arm64) src: sn bytes
    return sn
}
"""
    with tempfile.TemporaryDirectory() as td:
        fp = pathlib.Path(td) / "bad_stack.ode"
        fp.write_text(src, encoding="utf-8")
        try:
            ode_tool.run_check(str(fp), target="arm64")
            raise AssertionError("expected parse error for `stack(arm64) src: sn bytes` in body")
        except AssertionError:
            raise
        except Exception as e:
            diag = str(e)
        assert "unexpected token ':'" not in diag, f"still cryptic colon error:\n{diag}"
        assert "without `: type`" in diag or "parameter list" in diag, (
            f"missing clear stack(...) placement guidance:\n{diag}"
        )
    print("PASS test_3_stack_decl_with_type_colon_in_body_gives_clear_error")


def test_4_hint_for_byte_writing_callee_that_also_returns_value():
    """Step 8 (zstd_frame_decode astra/sol R3): Lean refusal for byte-writing callee returning
    a value must print a concrete hint explaining void `ensures` helpers."""
    h = ode_tool._diagnostic_hint(
        "refused: a called function that writes a run of bytes for its caller and does more: not here yet",
        "x86_64", info={"hl_meta": True},
    )
    assert h is not None, "no hint emitted for byte-writing + value-returning callee refusal"
    assert "void" in h or "omit `->`" in h or "ensures" in h, f"unclear hint: {h}"
    print("PASS test_4_hint_for_byte_writing_callee_that_also_returns_value")


def test_5_hint_for_spec_def_in_inequality_inside_maintains():
    """Step 8 (zstd_compressed_block sol x86_64 R5): Lean refusal `a use of a definition can
    only be said to be equal to a number` must print a hint explaining `v == spec.f(...)`."""
    h = ode_tool._diagnostic_hint(
        "refused: a use of a definition can only be said to be equal to a number",
        "x86_64", info={"hl_meta": True},
    )
    assert h is not None, "no hint emitted for spec-def inequality refusal"
    assert "==" in h and ("maintains" in h or "join" in h), f"unclear hint: {h}"
    print("PASS test_5_hint_for_spec_def_in_inequality_inside_maintains")


if __name__ == "__main__":
    test_1_prove_gaveup_saves_deepest_proof_not_empty()
    test_2_multiline_join_maintains_with_var_named_b_compiles_and_verifies_both_isas()
    test_3_stack_decl_with_type_colon_in_body_gives_clear_error()
    test_4_hint_for_byte_writing_callee_that_also_returns_value()
    test_5_hint_for_spec_def_in_inequality_inside_maintains()
    print("ALL_C216_TESTS_OK 5/5")
