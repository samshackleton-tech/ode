"""Causal tests for `paper/PROPOSALS/composable-byte-ensures.md`:

1. `clear_output(out)` (`zero_output`) + `emit_payload(out, ...)` (`scanned_output`)
   composing into a caller ensuring `combined_out(src, sn)` on both `x86_64` and `arm64`
   (`--verifier both`).
2. Multi-word helper chain (`emit_words(out, w0..w3)` -> `stage1(out, ...)` -> `entry_words`)
   — the exact X25519 multi-word byte-buffer composition pattern, dual-ISA `--verifier both`.
3. Loop filling `out[..i] = zero_output()` returning under a conditional `combined_out(src, sn)`
   on the invalid branch (`x86_64` and `arm64`, `--verifier both`).
4. Negative control: calling `clear_output(out)` on the valid branch where `combined_out != 0`
   must be refused.
5. Negative control: partial loop (`0..31` for a 32-byte `ensures`) must be refused.
6. Negative control: wrong word passed into `emit_words` inside `stage1` must be refused.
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


CLEAR_AND_EMIT_SRC = """
def zero32() {
    [0 for i in 0..32]
}

def pay_byte(src, sn, start, i) {
    if start + i < sn then src[start + i] else 0
}

def scanned32(src, sn, start) {
    [pay_byte(src, sn, start, i) for i in 0..32]
}

def is_ok(src, sn) {
    if sn < 2 then 0
    else if src[0] == 77 then 1
    else 0
}

def combined32(src, sn) {
    [if is_ok(src, sn) == 1 then pay_byte(src, sn, 2, i) else 0 for i in 0..32]
}

fn clear_out(out: 32 bytes)
    ensures out = zero32()
{
    for i in 0..32
        writes out[.. i] = zero32()
    {
        out[i] := 0
    }
}

fn emit_pay(out: 32 bytes, src: sn bytes, sn: number, start: u64)
    requires sn <= 64, start <= 64
    requires disjoint(out, src, 1)
    ensures out = scanned32(src, sn, start)
    trace depends on src, sn, start
{
    for i in 0..32
        writes out[.. i] = scanned32(src, sn, start)
    {
        if start + i < sn {
            out[i] := src[start + i]
        } else {
            out[i] := 0
        }
    }
}

fn decode32(out: 32 bytes, src: sn bytes, sn: number) -> u64
    requires sn <= 64
    requires disjoint(out, src, 1)
    ensures out = combined32(src, sn)
    returns is_ok(src, sn) below 2
    trace depends on src, sn
    stack 256
{
    if sn < 2 {
        clear_out(out)
        return 0
    }
    if src[0] != 77 {
        clear_out(out)
        return 0
    }
    emit_pay(out, src, sn, 2)
    return 1
}
"""

MULTIWORD_CHAIN_SRC = """
def byte_of(w, k) {
    if k == 0 then w % 256
    else if k == 1 then (w / 256) % 256
    else if k == 2 then (w / 65536) % 256
    else if k == 3 then (w / 16777216) % 256
    else if k == 4 then (w / 4294967296) % 256
    else if k == 5 then (w / 1099511627776) % 256
    else if k == 6 then (w / 281474976710656) % 256
    else (w / 72057594037927936) % 256
}

def word_byte(w0, w1, i) {
    if i < 8 then byte_of(w0, i)
    else byte_of(w1, i - 8)
}

def pack_byte(w0, w1, i) {
    word_byte(w0, w1, i)
}

def words16(w0, w1) {
    [pack_byte(w0, w1, i) for i in 0..16]
}

def step1_w(a, b, k) {
    if k == 0 then (a + b) % 4294967296
    else (a + b + 7) % 4294967296
}

def stage1_byte(a, b, i) {
    pack_byte(step1_w(a, b, 0), step1_w(a, b, 1), i)
}

def stage1_bytes(a, b) {
    [stage1_byte(a, b, i) for i in 0..16]
}

def entry_byte(a, b, i) {
    stage1_byte(a + 1, b, i)
}

def entry_bytes(a, b) {
    [entry_byte(a, b, i) for i in 0..16]
}

fn emit_words16(out: 16 bytes, w0: u64, w1: u64)
    ensures out = words16(w0, w1)
{
    unroll i in 0..8 {
        out[i] := (w0 >> (8 * i)) & 255
    }
    unroll i in 0..8 {
        out[8 + i] := (w1 >> (8 * i)) & 255
    }
}

fn stage1(out: 16 bytes, a: u64, b: u64)
    requires a <= 1000000, b <= 1000000
    ensures out = stage1_bytes(a, b)
    stack 128
{
    let w0 := a + b
    let w1 := a + b + 7
    emit_words16(out, w0, w1)
}

fn entry_words(out: 16 bytes, a: u64, b: u64)
    requires a <= 100000, b <= 100000
    ensures out = entry_bytes(a, b)
    stack 256
{
    let a1 := a + 1
    stage1(out, a1, b)
}
"""

LOOP_DIFF_DEF_SRC = """
def zero32() {
    [0 for i in 0..32]
}

def cond32(flag) {
    [if flag == 0 then 0 else 1 for i in 0..32]
}

fn loop_zero_for_cond(out: 32 bytes, flag: u64)
    requires flag == 0
    ensures out = cond32(flag)
    stack 128
{
    for i in 0..32
        writes out[.. i] = zero32()
    {
        out[i] := 0
    }
}
"""

BAD_CLEAR_ON_VALID_SRC = CLEAR_AND_EMIT_SRC.replace(
    "emit_pay(out, src, sn, 2)",
    "clear_out(out)",
)

BAD_PARTIAL_LOOP_SRC = LOOP_DIFF_DEF_SRC.replace(
    "for i in 0..32",
    "for i in 0..31",
)

BAD_WRONG_WORD_SRC = MULTIWORD_CHAIN_SRC.replace(
    "let w1 := a + b + 7",
    "let w1 := a + b + 8",
)


def test_1_clear_and_emit_helpers_dual_isa():
    for tgt in ("x86_64", "arm64"):
        r = _run_pack(CLEAR_AND_EMIT_SRC, "decode32", tgt)
        assert r.returncode == 0, f"{tgt} failed:\n{r.stdout}\n{r.stderr}"
        assert "odeverify (shown)" in r.stdout and "verify2 (shown)" in r.stdout, r.stdout
    print("PASS test_1_clear_and_emit_helpers_dual_isa")


def test_2_multiword_byte_helper_chain_dual_isa():
    for tgt in ("x86_64", "arm64"):
        r = _run_pack(MULTIWORD_CHAIN_SRC, "entry_words", tgt)
        assert r.returncode == 0, f"{tgt} failed:\n{r.stdout}\n{r.stderr}"
        assert "odeverify (shown)" in r.stdout and "verify2 (shown)" in r.stdout, r.stdout
    print("PASS test_2_multiword_byte_helper_chain_dual_isa")


def test_3_loop_diff_def_dual_isa():
    for tgt in ("x86_64", "arm64"):
        r = _run_pack(LOOP_DIFF_DEF_SRC, "loop_zero_for_cond", tgt)
        assert r.returncode == 0, f"{tgt} failed:\n{r.stdout}\n{r.stderr}"
        assert "odeverify (shown)" in r.stdout and "verify2 (shown)" in r.stdout, r.stdout
    print("PASS test_3_loop_diff_def_dual_isa")


def test_4_negative_wrong_helper_on_valid_refused():
    r = _run_pack(BAD_CLEAR_ON_VALID_SRC, "decode32", "x86_64")
    assert r.returncode != 0, f"clear_out on valid branch MUST be refused:\n{r.stdout}\n{r.stderr}"
    print("PASS test_4_negative_wrong_helper_on_valid_refused")


def test_5_negative_partial_loop_refused():
    r = _run_pack(BAD_PARTIAL_LOOP_SRC, "loop_zero_for_cond", "arm64")
    assert r.returncode != 0, f"partial loop 0..31 MUST be refused:\n{r.stdout}\n{r.stderr}"
    print("PASS test_5_negative_partial_loop_refused")


def test_6_negative_wrong_word_in_chain_refused():
    r = _run_pack(BAD_WRONG_WORD_SRC, "entry_words", "x86_64")
    assert r.returncode != 0, f"wrong w1 in multiword chain MUST be refused:\n{r.stdout}\n{r.stderr}"
    print("PASS test_6_negative_wrong_word_in_chain_refused")


if __name__ == "__main__":
    test_1_clear_and_emit_helpers_dual_isa()
    test_2_multiword_byte_helper_chain_dual_isa()
    test_3_loop_diff_def_dual_isa()
    test_4_negative_wrong_helper_on_valid_refused()
    test_5_negative_partial_loop_refused()
    test_6_negative_wrong_word_in_chain_refused()
    print("ALL_COMPOSABLE_BYTE_ENSURES_TESTS_PASSED")
