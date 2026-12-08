"""Causal tests for `paper/PROPOSALS/open-defined-nat-hold.md`:

When `openCallWith` opens a specification call `c` whose value is already known to be a
defined `Nat` (`knownDefinedNat` or `knownValue` in `s.spec`) with plainly non-negative
arguments, `sevalWith` runs with `holdOk = true` so unconditionally evaluated scalar spine
subcalls (such as an unbounded recursive helper `inner_pack`) may be held via `t hold`.

1. Positive (dual-ISA `x86_64` and `arm64`, `--verifier both`): helper returns
   `proj_len(src, sn, start) = (inner_pack(src, sn, start, 0) / 2) % 512` (`below 257`),
   caller verifies `outer_len(src, sn)` calling the same `inner_pack` without unfolding
   `inner_pack` at the caller.
2. Negative control (wrong projection divisor): helper returns `(inner_pack / 4) % 512`
   while caller claims `(inner_pack / 2) % 512` -> must be refused.
3. Negative control (non-defined goal call): caller without a defined-call hypothesis
   cannot hold an unbounded recursive `inner_pack` -> must be refused.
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
        env = dict(os.environ, ODE_PROOF_CACHE="0")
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


PROJ_POS_SRC = """
def inner_pack(s, n, p, pos) {
    if p + 2 > n then 0
    else if s[p] == 0 then 1 + pos * 2 + (p + 2) * 1024
    else if pos + s[p + 1] > 256 then 0
    else inner_pack(s, n, p + 2, pos + s[p + 1])
}

def outer_len(s, n) {
    if n < 2 then 257
    else (inner_pack(s, n, 0, 0) / 2) % 512
}

def proj_len(s, n) {
    (inner_pack(s, n, 0, 0) / 2) % 512
}

fn bounded_proj(s: n bytes, n: number)
    requires n <= 256
    returns proj_len(s, n) below 257
    trace depends on s, n
{
    var p: u64 := 0
    var pos: u64 := 0
    while p + 2 <= n
        maintains p <= n, pos <= 256
        maintains inner_pack(s, n, 0, 0) == inner_pack(s, n, p, pos)
        decreases n - p
    {
        let tag := s[p]
        if tag == 0 {
            return pos
        }
        let next := pos + s[p + 1]
        if next > 256 {
            return 0
        }
        p += 2
        pos := next
    }
    return 0
}

fn entry_proj(s: n bytes, n: number) -> u64
    requires n <= 256
    returns outer_len(s, n) below 258
    trace depends on s, n
    stack 128
{
    if n < 2 { return 257 }
    return bounded_proj(s, n)
}
"""

PROJ_WRONG_SRC = PROJ_POS_SRC.replace(
    "def proj_len(s, n) {\n    (inner_pack(s, n, 0, 0) / 2) % 512\n}",
    "def proj_len(s, n) {\n    (inner_pack(s, n, 0, 0) / 4) % 512\n}",
).replace(
    "if tag == 0 {\n            return pos\n        }",
    "if tag == 0 {\n            return pos >> 1\n        }",
)

UNBOUNDED_DIRECT_BAD_SRC = """
def rec_bad(s, n, p) {
    if p >= n then 0
    else rec_bad(s, n, p + 1) + s[p]
}

fn bad_no_def(s: n bytes, n: number) -> u64
    requires n <= 16
    returns (rec_bad(s, n, 0) / 2) % 256 below 256
    trace depends on s, n
    stack 128
{
    return 0
}
"""


def test_1_open_defined_nat_hold_dual_isa():
    for tgt in ("x86_64", "arm64"):
        r = _run_pack(PROJ_POS_SRC, "entry_proj", tgt)
        assert r.returncode == 0, f"{tgt} failed:\n{r.stdout}\n{r.stderr}"
        assert "odeverify (shown)" in r.stdout and "verify2 (shown)" in r.stdout, r.stdout
    print("PASS test_1_open_defined_nat_hold_dual_isa")


def test_2_wrong_projection_refused():
    r = _run_pack(PROJ_WRONG_SRC, "entry_proj", "x86_64")
    assert r.returncode != 0, f"wrong projection MUST be refused:\n{r.stdout}\n{r.stderr}"
    print("PASS test_2_wrong_projection_refused")


def test_3_unbounded_goal_without_defined_hyp_refused():
    r = _run_pack(UNBOUNDED_DIRECT_BAD_SRC, "bad_no_def", "x86_64")
    assert r.returncode != 0, f"unbounded direct goal MUST be refused:\n{r.stdout}\n{r.stderr}"
    print("PASS test_3_unbounded_goal_without_defined_hyp_refused")


if __name__ == "__main__":
    test_1_open_defined_nat_hold_dual_isa()
    test_2_wrong_projection_refused()
    test_3_unbounded_goal_without_defined_hyp_refused()
    print("ALL_OPEN_DEFINED_NAT_HOLD_TESTS_PASSED")
