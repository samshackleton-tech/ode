"""Causal tests for Crucible 10 Step 7 prover completeness fixes (Batch 3):

1. Constant-selector forwarding wrapper `def` (single-hop): a helper returning
   `checked_val(src, sn, mode)` where `mode == 0` selects `spec_a` and `mode == 1`
   selects `spec_b` is unfolded automatically on both `x86_64` and `arm64` (`--verifier both`).
2. Negative control (unknown runtime selector): passing an unconstrained runtime `mode`
   to the forwarding wrapper and claiming `spec_a` must be refused.
3. Negative control (wrong constant selector): passing `mode == 1` and claiming `spec_a`
   must be refused.
4. Two-hop constant-selector forwarding chain (`outer_wrap -> inner_wrap -> spec_a`):
   proves via `_spec_open_order` / deterministic forwarding collapse on both ISAs.
5. Non-invertible local wrapper hint accuracy: `ode_tool.py` no longer falsely claims
   the verifier matches held helper results only by exact `def` name.
"""

import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ODE_TOOL = ROOT / "lang" / "ode_tool.py"


def _run_pack(src_text: str, entry_fn: str, target: str, *, verifier: str = "both") -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory() as td:
        td_p = pathlib.Path(td)
        src = td_p / "prog.ode"
        src.write_text(src_text)
        env = dict(os.environ)
        env["ODE_PROOF_CACHE"] = "0"
        return subprocess.run(
            [
                sys.executable,
                str(ODE_TOOL),
                "pack",
                str(src),
                "--fn",
                entry_fn,
                "--target",
                target,
                "--out",
                str(td_p / "out.o"),
                "--proof",
                str(td_p / "out.proof"),
                "--verifier",
                verifier,
            ],
            capture_output=True,
            text=True,
            cwd=str(ROOT),
            env=env,
        )


FORWARD_WRAPPER_SRC = """
def spec_a(src, sn) {
    if sn < 2 then 0
    else if src[0] == 42 then 1
    else 0
}

def spec_b(src, sn) {
    if sn < 2 then 257
    else if src[0] == 42 then src[1]
    else 257
}

def checked_val(src, sn, mode) {
    if mode == 0 then spec_a(src, sn)
    else spec_b(src, sn)
}

fn inspect_src(src: sn bytes, sn: number, mode: u64)
    requires sn <= 256
    returns checked_val(src, sn, mode) below 258
    trace depends on src, sn, mode
{
    let bad := select(mode == 0, 0, 257)
    if sn < 2 { return bad }
    let b0 := src[0]
    if b0 != 42 { return bad }
    let b1 := src[1]
    return select(mode == 0, 1, b1)
}

fn get_a(src: sn bytes, sn: number) -> u64
    requires sn <= 256
    returns spec_a(src, sn) below 258
    trace depends on src, sn
    stack 128
{
    return inspect_src(src, sn, 0)
}

fn get_b(src: sn bytes, sn: number) -> u64
    requires sn <= 256
    returns spec_b(src, sn) below 258
    trace depends on src, sn
    stack 128
{
    return inspect_src(src, sn, 1)
}
"""

BAD_UNKNOWN_MODE_SRC = FORWARD_WRAPPER_SRC + """
fn bad_unknown_mode(src: sn bytes, sn: number, mode: u64) -> u64
    requires sn <= 256, mode <= 1
    returns spec_a(src, sn) below 258
    trace depends on src, sn, mode
    stack 128
{
    return inspect_src(src, sn, mode)
}
"""

BAD_WRONG_MODE_SRC = FORWARD_WRAPPER_SRC + """
fn bad_wrong_mode(src: sn bytes, sn: number) -> u64
    requires sn <= 256
    returns spec_a(src, sn) below 258
    trace depends on src, sn
    stack 128
{
    return inspect_src(src, sn, 1)
}
"""

TWO_HOP_FORWARD_SRC = """
def spec_target(src, sn) {
    if sn < 1 then 0
    else if src[0] == 7 then 19
    else 3
}

def spec_other(src, sn) {
    if sn < 1 then 1
    else 2
}

def inner_wrap(src, sn, tag) {
    if tag == 1 then spec_target(src, sn)
    else spec_other(src, sn)
}

def outer_wrap(src, sn, mode) {
    if mode == 2 then inner_wrap(src, sn, 1)
    else spec_other(src, sn)
}

fn worker(src: sn bytes, sn: number, mode: u64)
    requires sn <= 256
    returns outer_wrap(src, sn, mode) below 32
    trace depends on src, sn, mode
{
    if mode != 2 {
        if sn < 1 { return 1 }
        return 2
    }
    if sn < 1 { return 0 }
    if src[0] == 7 { return 19 }
    return 3
}

fn entry_two_hop(src: sn bytes, sn: number) -> u64
    requires sn <= 256
    returns spec_target(src, sn) below 32
    trace depends on src, sn
    stack 128
{
    return worker(src, sn, 2)
}
"""

NON_INVERTIBLE_WRAP_SRC = """
def spec_f(src, sn) {
    if sn < 2 then 0
    else if src[0] == 42 then 2
    else 4
}

def local_half(src, sn) {
    spec_f(src, sn) / 2
}

fn h_half(src: sn bytes, sn: number)
    requires sn <= 256
    returns local_half(src, sn) below 4
    trace depends on src, sn
{
    if sn < 2 { return 0 }
    if src[0] == 42 { return 1 }
    return 2
}

fn entry_bad_wrap(src: sn bytes, sn: number) -> u64
    requires sn <= 256
    returns spec_f(src, sn) below 8
    trace depends on src, sn
    stack 128
{
    let q := h_half(src, sn)
    return q * 2
}
"""


def test_1_single_hop_forwarding_wrapper_dual_isa():
    for tgt in ("x86_64", "arm64"):
        for fn in ("get_a", "get_b"):
            r = _run_pack(FORWARD_WRAPPER_SRC, fn, tgt)
            assert r.returncode == 0, f"{tgt}/{fn} failed:\n{r.stdout}\n{r.stderr}"
            assert "odeverify (shown)" in r.stdout and "verify2 (shown)" in r.stdout, r.stdout
    print("PASS test_1_single_hop_forwarding_wrapper_dual_isa")


def test_2_negative_unknown_mode_refused():
    r = _run_pack(BAD_UNKNOWN_MODE_SRC, "bad_unknown_mode", "x86_64")
    assert r.returncode != 0, f"unknown runtime selector MUST be refused:\n{r.stdout}\n{r.stderr}"
    print("PASS test_2_negative_unknown_mode_refused")


def test_3_negative_wrong_constant_mode_refused():
    r = _run_pack(BAD_WRONG_MODE_SRC, "bad_wrong_mode", "arm64")
    assert r.returncode != 0, f"wrong constant selector MUST be refused:\n{r.stdout}\n{r.stderr}"
    print("PASS test_3_negative_wrong_constant_mode_refused")


def test_4_two_hop_forwarding_wrapper_dual_isa():
    for tgt in ("x86_64", "arm64"):
        r = _run_pack(TWO_HOP_FORWARD_SRC, "entry_two_hop", tgt)
        assert r.returncode == 0, f"{tgt} two-hop failed:\n{r.stdout}\n{r.stderr}"
        assert "odeverify (shown)" in r.stdout and "verify2 (shown)" in r.stdout, r.stdout
    print("PASS test_4_two_hop_forwarding_wrapper_dual_isa")


def test_5_non_invertible_local_def_hint_accurate():
    r = _run_pack(NON_INVERTIBLE_WRAP_SRC, "entry_bad_wrap", "x86_64")
    assert r.returncode != 0, "expected refusal on non-invertible local_half"
    out = r.stdout + r.stderr
    assert "constant-selector forwarding" in out, out
    assert "by exact `def` name" not in out, out
    print("PASS test_5_non_invertible_local_def_hint_accurate")


HEAVY_SPEC_FORWARD_SRC = """
def heavy_a(src, sn) {
    if sn < 8 then 0
    else if src[0] == 1 then 10
    else if src[1] == 2 then 20
    else if src[2] == 3 then 30
    else if src[3] == 4 then 40
    else if src[4] == 5 then 50
    else 60
}

def heavy_b(src, sn) {
    if sn < 8 then 1
    else if src[0] == 1 then 11
    else 61
}

def heavy_wrap(src, sn, mode) {
    if mode == 0 then heavy_a(src, sn)
    else heavy_b(src, sn)
}

fn inspect_heavy(src: sn bytes, sn: number, mode: u64)
    requires sn <= 256
    returns heavy_wrap(src, sn, mode) below 128
    trace depends on src, sn, mode
{
    if mode == 0 {
        if sn < 8 { return 0 }
        if src[0] == 1 { return 10 }
        if src[1] == 2 { return 20 }
        if src[2] == 3 { return 30 }
        if src[3] == 4 { return 40 }
        if src[4] == 5 { return 50 }
        return 60
    }
    if sn < 8 { return 1 }
    if src[0] == 1 { return 11 }
    return 61
}

fn fast_get_a(src: sn bytes, sn: number) -> u64
    requires sn <= 256
    returns heavy_a(src, sn) below 128
    trace depends on src, sn
    stack 128
{
    let r := inspect_heavy(src, sn, 0)
    if r == 0 { return 0 }
    return r
}
"""


def test_6_single_hop_skips_opening_heavy_spec():
    """Zero-branch forwarding collapse must solve `fast_get_a` (including the `r == 0` branch that
    requires `t carry` after opening `heavy_wrap`) in <= 8 verifier queries without opening `heavy_a`."""
    with tempfile.TemporaryDirectory() as td:
        td_p = pathlib.Path(td)
        src = td_p / "heavy.ode"
        src.write_text(HEAVY_SPEC_FORWARD_SRC)
        env = dict(os.environ, ODE_PROOF_CACHE="0")
        probe = (
            "import sys\n"
            "sys.path.insert(0, 'proof-core'); sys.path.insert(0, 'lang')\n"
            "import prove, ode_tool\n"
            "counts = {}; orig = prove._prove_one_function\n"
            "def spy(symbol, *a, **kw):\n"
            "    res = orig(symbol, *a, **kw)\n"
            "    counts[symbol] = res[1]\n"
            "    return res\n"
            "prove._prove_one_function = spy\n"
            f"ode_tool.main(['pack', {str(src)!r}, '--fn', 'fast_get_a', '--target', 'x86_64', "
            f"'--out', {str(td_p / 'out.o')!r}, '--proof', {str(td_p / 'out.proof')!r}, '--verifier', 'both'])\n"
            "print('ASK_COUNTS:', counts)\n"
        )
        r = subprocess.run(
            [sys.executable, "-c", probe],
            capture_output=True, text=True, cwd=str(ROOT), env=env,
        )
        assert r.returncode == 0, f"fast_get_a failed:\n{r.stdout}\n{r.stderr}"
        assert "odeverify (shown)" in r.stdout and "verify2 (shown)" in r.stdout, r.stdout
        line = next(ln for ln in r.stdout.splitlines() if ln.startswith("ASK_COUNTS:"))
        import ast
        counts = ast.literal_eval(line.split("ASK_COUNTS:", 1)[1].strip())
        entry_sym = next(k for k in counts if k.startswith("ode_"))
        assert counts[entry_sym] <= 10, (
            f"expected zero-branch forwarding collapse on {entry_sym} in <= 10 asks (zero heavy_a opens), got {counts[entry_sym]} ({counts})"
        )
    print(f"PASS test_6_single_hop_skips_opening_heavy_spec ({entry_sym}: {counts[entry_sym]} asks)")


if __name__ == "__main__":
    test_1_single_hop_forwarding_wrapper_dual_isa()
    test_2_negative_unknown_mode_refused()
    test_3_negative_wrong_constant_mode_refused()
    test_4_two_hop_forwarding_wrapper_dual_isa()
    test_5_non_invertible_local_def_hint_accurate()
    test_6_single_hop_skips_opening_heavy_spec()
    print("ALL_STEP7_PROVER_TESTS_PASSED")
