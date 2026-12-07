"""Causal tests for Commit 199: trace-clean local stack buffers (`SMarks.frq`).

Verifies on both x86_64 and arm64 with both Lean (`odeverify`) and Rust (`ode-verify2`):
  1. Dynamic 1-byte loads `buf[i]` from a clean `FrameRun` can drive branches & table lookups.
  2. Passing a clean `FrameRun` to a callee whose `trace depends on` includes it works inside loops.
  3. Negative soundness guard: a `FrameRun` whose `ensures` depends on hidden data MUST be refused
     when read into a branch or passed to a trace-visible callee (both Lean and Rust).
  4. Negative soundness guard: overwriting a clean `FrameRun` with hidden data MUST invalidate
     cleanliness and refuse subsequent branches on `buf[i]` (both Lean and Rust).
  5. Negative soundness guard: a call writing a hidden value into the same frame buffer MUST
     invalidate `frq` so subsequent branches or trace-visible calls are refused (both Lean and Rust).
"""
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "proof-core"))
sys.path.insert(0, str(ROOT / "kcheck"))

import ode_audit
import ode_unified
import odec
import prove
import statement
from statement import table_for

ODEVERIFY = ROOT / "proof-core" / ".lake" / "build" / "bin" / "odeverify"
VERIFY2 = ROOT / "proof-core" / "verify2-rs" / "target" / "release" / "ode-verify2"


def _run_verifier(bin_path: pathlib.Path, stmt: str, proof: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory() as td:
        sp = pathlib.Path(td) / "t.stmt"
        pp = pathlib.Path(td) / "t.proof"
        sp.write_text(stmt, encoding="utf-8")
        pp.write_text(proof, encoding="utf-8")
        return subprocess.run(
            [str(bin_path), table_for(str(sp)), str(sp), str(pp)],
            capture_output=True,
            text=True,
        )


def _verify_both_fail(src, fn_name, helper_fn_names, target):
    """Compile helpers + leaky caller, prove helpers, and confirm BOTH Lean odeverify
    and Rust ode-verify2 explicitly emit `refused:` on the leaky caller."""
    with tempfile.TemporaryDirectory() as d:
        dp = pathlib.Path(d)
        src_path = dp / f"{fn_name}.ode"
        src_path.write_text(src, encoding="utf-8")
        all_fns = list(helper_fn_names) + [fn_name]
        parsed = ode_unified.parse_unified(src)
        spec_txt, _ = ode_unified.extract_spec(
            parsed,
            target_key=target,
            fn_name=None,
            include_calling=True,
            src=str(src_path),
            fn_names=all_fns,
        )
        objs = {}
        pls = {}
        for fn in all_fns:
            op = dp / f"{fn}.o"
            odec.build(str(src_path), fn, str(op), target=target)
            objs[fn] = op
            plp = dp / f"{fn}.places"
            plp.write_text(odec.places(str(src_path), fn, target=target), encoding="utf-8")
            pls[fn] = plp
        sf = dp / "t.spec"
        sf.write_text(spec_txt, encoding="utf-8")
        st = dp / "helpers.stmt"
        pr = dp / "helpers.proof"
        helper_args = [f"{objs[h]}:{h}:{pls[h]}" for h in helper_fn_names]
        subprocess.run(
            [sys.executable, str(ROOT / "proof-core" / "prove.py"), str(sf), str(st), str(pr)] + helper_args,
            check=True,
            capture_output=True,
            text=True,
        )
        base_proof = pr.read_text(encoding="utf-8").rstrip()
        stmt_txt = "\n".join(
            statement.statement(spec_txt, [(str(objs[fn]), fn) for fn in all_fns])
        ) + "\n"
        full_proof = f"{base_proof}\nfor {fn_name}\n"
        for label, bin_p in (("odeverify", ODEVERIFY), ("ode-verify2", VERIFY2)):
            cp = _run_verifier(bin_p, stmt_txt, full_proof)
            out = (cp.stdout + "\n" + cp.stderr).strip()
            assert cp.returncode != 0, f"{label} unexpectedly accepted {fn_name} ({target}): {out}"
            assert "refused:" in out, f"{label} did not emit refused: on {fn_name} ({target}): {out}"


class TestCleanFrameRuns(unittest.TestCase):
    def test_01_dynamic_load_branch_and_table_index_both_isas(self):
        """A `buf` filled by a `traceClean` byte-ensuring callee allows dynamic `buf[i]` loads
        to drive branches and index another clean table, verified by both Lean and Rust."""
        src = r"""
def mk_idx(src, i) { src[i] % 16 }
def mk_buf(src) { [mk_idx(src, i) for i in 0..32] }

def lookup_at(tbl, src, k) {
    if k >= 32 then 0
    else if mk_idx(src, k) < 8 then tbl[mk_idx(src, k)]
    else if mk_idx(src, k) < 16 then tbl[15 - mk_idx(src, k)]
    else 0
}

def sum_from(tbl, src, k, acc) {
    if k >= 32 then acc
    else sum_from(tbl, src, k + 1, acc + lookup_at(tbl, src, k))
}

fn fill_idx(dst: 32 bytes, src: 32 bytes)
    requires disjoint(dst, src, 1)
    ensures dst = mk_buf(src)
    trace depends on src
    stack 0
{
    for i in 0..32
        writes dst[.. i] = mk_buf(src)
    {
        dst[i] := src[i] & 15
    }
}

fn run_lookup(tbl: 16 bytes, src: 32 bytes) -> u64
    returns sum_from(tbl, src, 0, 0)
    trace depends on tbl, src
    stack 256
{
    buf tmp[32] align 16
    fill_idx(tmp, src)
    var acc: u64 := 0
    for k in 0..32
        maintains acc <= k * 255
        maintains sum_from(tbl, src, k, acc) == sum_from(tbl, src, 0, 0)
    {
        let idx: u64 := tmp[k]
        if idx < 8 {
            acc += tbl[idx]
        } else if idx < 16 {
            acc += tbl[15 - idx]
        }
    }
    return acc
}
"""
        cids = {}
        with tempfile.TemporaryDirectory() as d:
            sp = os.path.join(d, "t1.ode")
            with open(sp, "w") as f:
                f.write(src)
            for tgt in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    sp, None,
                    os.path.join(d, f"t1_{tgt}.o"),
                    os.path.join(d, f"t1_{tgt}.proof"),
                    fn_name="run_lookup", target=tgt, c_abi=True, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", (tgt, res))
                cids[tgt] = res["contract_b32"]
        self.assertEqual(cids["x86_64"], cids["arm64"])

    def test_02_pass_clean_buf_to_trace_visible_callee_in_loop_both_isas(self):
        """Passing a clean `FrameRun` into a callee whose `trace depends on` includes it
        works across loop iterations and chained `callB` outputs on both ISAs."""
        src = r"""
def shift_b(src, i) { (src[i] + 3) % 256 }
def mk_s(src) { [shift_b(src, i) for i in 0..64] }

def pick_b(x) {
    if x < 128 then (x * 2) % 256
    else (x + 1) % 256
}

def out_bytes(src) { [pick_b(shift_b(src, i)) for i in 0..64] }

fn step_make(dst: 64 bytes, src: 64 bytes)
    requires disjoint(dst, src, 1)
    ensures dst = mk_s(src)
    trace depends on src
    stack 0
{
    for i in 0..64
        writes dst[.. i] = mk_s(src)
    {
        dst[i] := (src[i] + 3) & 255
    }
}

fn step_pick(s: 64 bytes, k: number) -> u64
    requires k < 64
    returns pick_b(s[k]) below 256
    trace depends on s, k
    stack 0
{
    let b: u64 := s[k]
    if b < 128 { return (b * 2) & 255 }
    return (b + 1) & 255
}

fn pipeline(out: 64 bytes, src: 64 bytes)
    requires disjoint(out, src, 1)
    ensures out = out_bytes(src)
    trace depends on src
    stack 256
{
    buf mid[64] align 16
    step_make(mid, src)
    for k in 0..64
        writes out[.. k] = out_bytes(src)
    {
        let v: u64 := step_pick(mid, k)
        out[k] := v
    }
}
"""
        cids = {}
        with tempfile.TemporaryDirectory() as d:
            sp = os.path.join(d, "t2.ode")
            with open(sp, "w") as f:
                f.write(src)
            for tgt in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    sp, None,
                    os.path.join(d, f"t2_{tgt}.o"),
                    os.path.join(d, f"t2_{tgt}.proof"),
                    fn_name="pipeline", target=tgt, c_abi=True, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", (tgt, res))
                cids[tgt] = res["contract_b32"]
        self.assertEqual(cids["x86_64"], cids["arm64"])

    def test_03_hidden_framerun_branch_refused_both_isas(self):
        """NEGATIVE: A `FrameRun` filled from a hidden buffer MUST NOT enter `frq`;
        branching on `buf[0]` MUST be refused by both Lean and Rust."""
        src = r"""
def cp_b(k, i) { k[i] }
def cp_all(k) { [cp_b(k, i) for i in 0..16] }

fn copy_hidden(dst: 16 bytes, k: 16 bytes)
    requires disjoint(dst, k, 1)
    ensures dst = cp_all(k)
    trace depends on nothing
    stack 0
{
    for i in 0..16
        writes dst[.. i] = cp_all(k)
    {
        dst[i] := k[i]
    }
}

fn leak_from_hidden_buf(k: 16 bytes) -> u64
    returns if k[0] == 0 then 1 else 2
    trace depends on nothing
    stack 128
{
    buf tmp[16] align 16
    copy_hidden(tmp, k)
    let b: u64 := tmp[0]
    if b == 0 { return 1 }
    return 2
}
"""
        for tgt in ("x86_64", "arm64"):
            _verify_both_fail(src, "leak_from_hidden_buf", ["copy_hidden"], tgt)

    def test_04_hidden_framerun_call_arg_refused_both_isas(self):
        """NEGATIVE: Passing a `FrameRun` filled from hidden data to a callee whose
        `trace depends on` includes that buffer MUST be refused by both Lean and Rust."""
        src = r"""
def cp_b(k, i) { k[i] }
def cp_all(k) { [cp_b(k, i) for i in 0..16] }

fn copy_hidden(dst: 16 bytes, k: 16 bytes)
    requires disjoint(dst, k, 1)
    ensures dst = cp_all(k)
    trace depends on nothing
    stack 0
{
    for i in 0..16
        writes dst[.. i] = cp_all(k)
    {
        dst[i] := k[i]
    }
}

fn leaky_callee(b: 16 bytes) -> u64
    returns 0
    trace depends on b
    stack 0
{
    if b[0] == 0 { return 0 }
    return 0
}

fn call_leaky_on_hidden_buf(k: 16 bytes) -> u64
    returns 0
    trace depends on nothing
    stack 128
{
    buf tmp[16] align 16
    copy_hidden(tmp, k)
    let r: u64 := leaky_callee(tmp)
    return r
}
"""
        for tgt in ("x86_64", "arm64"):
            _verify_both_fail(src, "call_leaky_on_hidden_buf", ["copy_hidden", "leaky_callee"], tgt)

    def test_05_overwrite_clean_buf_with_hidden_call_refused_both_isas(self):
        """NEGATIVE: Filling `tmp` cleanly, then overwriting `tmp` via a hidden call MUST
        invalidate `(cw, 16)` in `frq` and refuse subsequent branches on `tmp[0]`."""
        src = r"""
def cp_b(k, i) { k[i] }
def cp_all(k) { [cp_b(k, i) for i in 0..16] }

fn copy_clean(dst: 16 bytes, p: 16 bytes)
    requires disjoint(dst, p, 1)
    ensures dst = cp_all(p)
    trace depends on p
    stack 0
{
    for i in 0..16
        writes dst[.. i] = cp_all(p)
    {
        dst[i] := p[i]
    }
}

fn copy_hidden(dst: 16 bytes, k: 16 bytes)
    requires disjoint(dst, k, 1)
    ensures dst = cp_all(k)
    trace depends on nothing
    stack 0
{
    for i in 0..16
        writes dst[.. i] = cp_all(k)
    {
        dst[i] := k[i]
    }
}

fn clobber_and_leak(p: 16 bytes, k: 16 bytes) -> u64
    returns if k[0] == 0 then 1 else 2
    trace depends on p
    stack 128
{
    buf tmp[16] align 16
    copy_clean(tmp, p)
    copy_hidden(tmp, k)
    let b: u64 := tmp[0]
    if b == 0 { return 1 }
    return 2
}
"""
        for tgt in ("x86_64", "arm64"):
            _verify_both_fail(src, "clobber_and_leak", ["copy_clean", "copy_hidden"], tgt)

    def test_06_scalar_store_clobber_clean_buf_refused_both_isas(self):
        """NEGATIVE: Filling `tmp` cleanly, then overwriting byte 0 with a hidden byte store
        `tmp[0] := k[0]` MUST invalidate `(cw, 16)` in `frq` and refuse branching on `tmp[0]`."""
        src = r"""
def cp_b(p, i) { p[i] }
def cp_all(p) { [cp_b(p, i) for i in 0..16] }

fn copy_clean(dst: 16 bytes, p: 16 bytes)
    requires disjoint(dst, p, 1)
    ensures dst = cp_all(p)
    trace depends on p
    stack 0
{
    for i in 0..16
        writes dst[.. i] = cp_all(p)
    {
        dst[i] := p[i]
    }
}

fn scalar_clobber_and_leak(p: 16 bytes, k: 16 bytes) -> u64
    returns if k[0] == 0 then 1 else 2
    trace depends on p
    stack 128
{
    buf tmp[16] align 16
    copy_clean(tmp, p)
    tmp[0] := k[0]
    let b: u64 := tmp[0]
    if b == 0 { return 1 }
    return 2
}
"""
        for tgt in ("x86_64", "arm64"):
            _verify_both_fail(src, "scalar_clobber_and_leak", ["copy_clean"], tgt)


if __name__ == "__main__":
    unittest.main()
