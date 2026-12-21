"""Differential tests for modular parallel discovery (`prove.py`) and
checkpointed `t split` / `t each` / `specGoalTask` replay (`ProveMain.lean`)."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "proof-core"))

import ode_audit
import prove
import session
import statement


SPLIT_AND_EACH_SRC = """
spec fn clamp_step(x: nat, lim: nat) -> nat {
    if x < lim { x + 1 } else { lim }
}

spec fn two_step(x: nat, lim: nat) -> nat {
    clamp_step(clamp_step(x, lim), lim)
}

spec fn fill_step(x: nat, i: nat) -> nat {
    if i == 0 { clamp_step(x, 200) }
    else if i == 1 { two_step(x, 200) }
    else if i == 2 { (x + 3) % 256 }
    else { (x + 7) % 256 }
}

spec fn fill_vec(x: nat) -> [4]u8 {
    [fill_step(x, i) for i in 0..4]
}

fn step_one(x: vartime u64 in 0..256, lim: vartime u64 in 0..255) -> vartime u64 in 0..256
    ensures result == clamp_step(x, lim)
    stack(0)
{
    var r: u64 := lim
    if x < lim {
        r := x + 1
    }
    return r
}

fn step_two(x: vartime u64 in 0..256, lim: vartime u64 in 0..255) -> vartime u64 in 0..256
    ensures result == two_step(x, lim)
    stack(64)
{
    let m: u64 = step_one(x, lim)
    return step_one(m, lim)
}

fn step_add3(x: vartime u64 in 0..256) -> vartime u64 in 0..256
    ensures result == (x + 3) % 256
    stack(0)
{
    return (x + 3) & 255
}

fn step_add7(x: vartime u64 in 0..256) -> vartime u64 in 0..256
    ensures result == (x + 7) % 256
    stack(0)
{
    return (x + 7) & 255
}

extern "C" fn fill4(out dst: [4]u8, x: vartime u64 in 0..256) -> vartime u64 in 0..256
    ensures dst == fill_vec(x), result == two_step(x, 200)
    stack(128)
{
    let b0: u64 = step_one(x, 200)
    let b1: u64 = step_two(x, 200)
    let b2: u64 = step_add3(x)
    let b3: u64 = step_add7(x)
    dst[0] := b0
    dst[1] := b1
    dst[2] := b2
    dst[3] := b3
    return b1
}
"""

TWO_SYM_FAIL_SRC = """
fn echo(x: u64) -> u64 requires x <= 10 ensures result == x stack(0) { return x }
fn bad_first(x: u64) -> u64 ensures result == x stack(32) { return echo(x) }
fn ok_mid(x: u64) -> u64 ensures result == x stack(0) { return x }
fn bad_second(x: u64) -> u64 ensures result == x stack(32) { return echo(x) }
extern "C" fn top(x: u64) -> u64 ensures result == x stack(128) {
    let a = bad_first(x)
    let b = ok_mid(a)
    return bad_second(b)
}
"""

TWO_CONC_FAIL_SRC = """
fn c1(x: vartime u64 in 0..100) -> vartime u64 ensures result == x + 1 stack(0) { return x + 2 }
fn c2(x: vartime u64 in 0..100) -> vartime u64 ensures result == x + 1 stack(0) { return x + 1 }
fn c3(x: vartime u64 in 0..100) -> vartime u64 ensures result == x + 3 stack(0) { return x + 4 }
fn c4(x: vartime u64 in 0..100) -> vartime u64 ensures result == x + 5 stack(0) { return x + 5 }
extern "C" fn top(x: vartime u64 in 0..100) -> vartime u64 ensures result == x + 10 stack(128) {
    let a = c1(x)
    let b = c2(x)
    let d = c3(x)
    let e = c4(x)
    return a + b + d + e
}
"""

EACH_AND_SPLIT_SRC = """
spec fn lo_val(x: nat, i: nat) -> nat {
    (x + i) % 256
}

spec fn hi_val(x: nat, i: nat) -> nat {
    if i == 0 { x % 256 }
    else if i == 1 { (x + 1) % 256 }
    else if i == 2 { (x + 2) % 256 }
    else { (x + 3) % 256 }
}

spec fn loop_vec(x: nat) -> [4]u8 {
    [lo_val(x, i) for i in 0..4]
}

spec fn spec_vec(x: nat) -> [4]u8 {
    [hi_val(x, i) for i in 0..4]
}

spec fn clip(x: nat) -> nat {
    if x < 10 { x } else { 10 }
}

fn loop_each(out dst: [4]u8, x: vartime u64 in 0..200)
    ensures dst == spec_vec(x)
    stack(0)
{
    for i in 0..4 invariant dst[0..i] == loop_vec(x)[0..i] {
        dst[i] := (x + i) & 255
    }
}

extern "C" fn entry(out dst: [4]u8, x: vartime u64 in 0..200) -> vartime u64 in 0..11
    ensures dst == spec_vec(x), result == clip(x)
    stack(128)
{
    loop_each(dst, x)
    var r: u64 := 10
    if x < 10 {
        r := x
    }
    return r
}
"""


def _norm_search(sc):
    """Strip wall-clock elapsed_s while preserving order, source, keys, digests, and counts."""
    out = []
    for sym, rec in sc.items():
        atts = [
            {k: v for k, v in a.items() if k != "elapsed_s"}
            for a in rec.get("attempts", ())
        ]
        out.append((
            sym,
            rec.get("function"),
            rec.get("role"),
            rec.get("source"),
            rec.get("order"),
            rec.get("cache_key"),
            rec.get("records_sha256"),
            rec.get("record_count"),
            rec.get("saved"),
            atts,
        ))
    return out


class ParallelProveTests(unittest.TestCase):
    def test_parallel_vs_sequential_bit_identical_and_outline_clean(self):
        for target in ("x86_64", "arm64"):
            with self.subTest(target=target), tempfile.TemporaryDirectory() as td:
                src = Path(td) / "split_each.ode"
                src.write_text(SPLIT_AND_EACH_SRC, encoding="utf-8")
                o_seq = Path(td) / "seq.o"
                o_par = Path(td) / "par.o"
                sc_seq = prove.SearchCounts()
                sc_par = prove.SearchCounts()

                with patch.dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_JOBS="1"):
                    r_seq = ode_audit.pack_verified(
                        str(src), str(o_seq), fn_name="fill4", target=target,
                        c_abi=True, verifier="both", search=sc_seq,
                    )
                with patch.dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_JOBS="4"):
                    r_par = ode_audit.pack_verified(
                        str(src), str(o_par), fn_name="fill4", target=target,
                        c_abi=True, verifier="both", search=sc_par,
                    )

                self.assertEqual(r_seq["verdict"], "shown")
                self.assertEqual(r_par["verdict"], "shown")
                self.assertEqual(o_seq.read_bytes(), o_par.read_bytes())
                self.assertEqual(_norm_search(sc_seq), _norm_search(sc_par))

                # Also check `odeprove --outline` on every function in the packed bundle
                # (verifies `retSplit`/`markSplit` boundary check against `caseSpans`).
                proof_text = ode_audit.read_proof(o_par).decode("utf-8")
                order, helpers, raw_proof = ode_audit.split_proof_bundle(proof_text)
                stmt_path = Path(td) / "b.statement"
                pf_path = Path(td) / "b.proof"
                canon_ocl = (
                    ode_audit.parse_elf64(o_par.read_bytes())["by_name"][ode_audit.CONTRACT_SECTION][0]["body"]
                    .decode("utf-8")
                )
                sym = r_par["symbol"]
                spec = ode_audit.ode_canon.bind_symbol(canon_ocl, sym)
                if helpers.strip():
                    spec = spec + "\n" + helpers
                ordered_fns = statement.ordered([(str(o_par), f) for f in order])
                statement.write_records(str(stmt_path), statement.statement(spec, ordered_fns))
                pf_path.write_text(raw_proof, encoding="utf-8")
                tab = statement.table_for(str(stmt_path))
                for fn_nm in order:
                    ol = subprocess.run(
                        [session.EXE, "--outline", fn_nm, "-", tab, str(stmt_path), str(pf_path)],
                        capture_output=True, text=True,
                    )
                    self.assertEqual(ol.returncode, 0, f"{target} {fn_nm}: {ol.stdout}\n{ol.stderr}")

    def test_from_the_start_fallback_matches_parallel(self):
        single = """
spec fn clamp_step(x: nat, lim: nat) -> nat {
    if x < lim { x + 1 } else { lim }
}
extern "C" fn step_one(x: vartime u64 in 0..256, lim: vartime u64 in 0..255) -> vartime u64 in 0..256
    ensures result == clamp_step(x, lim)
    stack(0)
{
    var r: u64 := lim
    if x < lim {
        r := x + 1
    }
    return r
}
"""
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "single.ode"
            src.write_text(single, encoding="utf-8")
            o_par = Path(td) / "par.o"
            o_fts = Path(td) / "fts.o"
            with patch.dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_JOBS="4"):
                r_par = ode_audit.pack_verified(
                    str(src), str(o_par), fn_name="step_one", target="x86_64",
                    c_abi=True, verifier="both",
                )
            with patch.dict(os.environ, ODE_PROOF_CACHE="0"), patch.object(prove, "FROM_THE_START", True):
                r_fts = ode_audit.pack_verified(
                    str(src), str(o_fts), fn_name="step_one", target="x86_64",
                    c_abi=True, verifier="both",
                )
            self.assertEqual(r_par["verdict"], "shown")
            self.assertEqual(r_fts["verdict"], "shown")
            self.assertEqual(o_par.read_bytes(), o_fts.read_bytes())

    def test_deterministic_primary_and_also_failures(self):
        for target in ("x86_64", "arm64"):
            with self.subTest(target=target), tempfile.TemporaryDirectory() as td:
                src = Path(td) / "two_fail.ode"
                src.write_text(TWO_SYM_FAIL_SRC, encoding="utf-8")
                with patch.dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_JOBS="1"):
                    with self.assertRaises(ode_audit.PackProofError) as e_seq:
                        ode_audit.pack_verified(
                            str(src), str(Path(td) / "s.o"), fn_name="top", target=target,
                            c_abi=True, verifier="both",
                        )
                with patch.dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_JOBS="4"):
                    with self.assertRaises(ode_audit.PackProofError) as e_par:
                        ode_audit.pack_verified(
                            str(src), str(Path(td) / "p.o"), fn_name="top", target=target,
                            c_abi=True, verifier="both",
                        )
                self.assertEqual(e_seq.exception.fn_sym, "bad_first")
                self.assertEqual(e_par.exception.fn_sym, "bad_first")
                self.assertEqual(e_seq.exception.pc, e_par.exception.pc)
                self.assertEqual(
                    [r["fn_sym"] for r in e_seq.exception.also_failures],
                    ["bad_second"],
                )
                self.assertEqual(
                    [r["fn_sym"] for r in e_par.exception.also_failures],
                    ["bad_second"],
                )

    def test_parallel_prefilter_preserves_failure_order(self):
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "two_conc.ode"
            src.write_text(TWO_CONC_FAIL_SRC, encoding="utf-8")
            with patch.dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_JOBS="1"):
                with self.assertRaises(ode_audit.PackProofError) as e_seq:
                    ode_audit.pack_verified(
                        str(src), str(Path(td) / "s.o"), fn_name="top", target="x86_64",
                        c_abi=True, verifier="both",
                    )
            with patch.dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_JOBS="4"):
                with self.assertRaises(ode_audit.PackProofError) as e_par:
                    ode_audit.pack_verified(
                        str(src), str(Path(td) / "p.o"), fn_name="top", target="x86_64",
                        c_abi=True, verifier="both",
                    )
            self.assertEqual(e_seq.exception.fn_sym, e_par.exception.fn_sym)
            self.assertEqual(
                [r["fn_sym"] for r in e_seq.exception.also_failures],
                [r["fn_sym"] for r in e_par.exception.also_failures],
            )

    def test_t_each_and_t_split_checkpointed_replay(self):
        for target in ("x86_64", "arm64"):
            with self.subTest(target=target), tempfile.TemporaryDirectory() as td:
                src = Path(td) / "each_split.ode"
                src.write_text(EACH_AND_SPLIT_SRC, encoding="utf-8")
                o_seq = Path(td) / "seq.o"
                o_par = Path(td) / "par.o"
                with patch.dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_JOBS="1"):
                    r_seq = ode_audit.pack_verified(
                        str(src), str(o_seq), fn_name="entry", target=target,
                        c_abi=True, verifier="both",
                    )
                with patch.dict(os.environ, ODE_PROOF_CACHE="0", ODE_PROVE_JOBS="4"):
                    r_par = ode_audit.pack_verified(
                        str(src), str(o_par), fn_name="entry", target=target,
                        c_abi=True, verifier="both",
                    )
                self.assertEqual(r_seq["verdict"], "shown")
                self.assertEqual(r_par["verdict"], "shown")
                self.assertEqual(o_seq.read_bytes(), o_par.read_bytes())
                proof_text = ode_audit.read_proof(o_par).decode("utf-8")
                self.assertIn("t each\n", proof_text)


if __name__ == "__main__":
    unittest.main()
