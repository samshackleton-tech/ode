"""Soundness & differential tests for the independent second verifier (`ode-verify2`).

Every test checks BOTH `odeverify` (Lean 4) and `ode-verify2` (Rust) on the exact
same `(table, statement, proof)` triple:
1. Positive regression: caller with `ensures` + `returns` ending in a tail call
   (`ct_base32_decode` pattern) must be `shown` by BOTH verifiers on x86-64 and arm64.
2. Adversarial soundness attacks (forged statements/proofs that `odeverify` refuses):
   - Forged tail call skipping caller byte-buffer `ensures`
   - Forged tail call skipping caller `returns` when callee has `ensuresw`
   - Trace-leak attack passing a value kept out of the trace through a plain helper
     whose contract has `returns` and branching on its result
   - AArch64 callee-saved vector clobber through a plain helper that omits `v8`
   - Tail call returning a value kept out of the trace when caller promises a clean result
3. Differential mutation sweep: deterministic proof/statement mutations across real
   programs must produce 100% verdict agreement between `odeverify` and `ode-verify2`.
"""

import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from lang import ode_audit


HAVE_LEAN = os.path.isfile(os.path.join(HERE, ".lake", "build", "bin", "odeverify"))


def _bins():
    lean_bin = ode_audit._find_odeverify(None)
    v2_cmd = ode_audit._find_verify2(None)
    return lean_bin, v2_cmd


def _run_both(table_path, stmt_txt, proof_txt):
    lean_bin, v2_cmd = _bins()
    with tempfile.TemporaryDirectory(prefix="v2_sound_") as td:
        sp = os.path.join(td, "test.stmt")
        pp = os.path.join(td, "test.proof")
        with open(sp, "w", encoding="utf-8") as f:
            f.write(stmt_txt)
        with open(pp, "w", encoding="utf-8") as f:
            f.write(proof_txt)
        rl = subprocess.run([lean_bin, table_path, sp, pp], capture_output=True, text=True)
        rv = subprocess.run(v2_cmd + [table_path, sp, pp], capture_output=True, text=True)
        return (rl.returncode, (rl.stdout + rl.stderr).strip()), (
            rv.returncode,
            (rv.stdout + rv.stderr).strip(),
        )


X86_TAB = os.path.join(ROOT, "core", "x86.tab")
ARM_TAB = os.path.join(ROOT, "arm64", "arm64.tab")


@unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify binary")
class Verify2SoundnessTests(unittest.TestCase):
    def test_01_tailcall_with_caller_ensures_dual_verified(self):
        """Caller with stride-5 `ensures out = ...` and `returns ...` ending in a tail call."""
        src = """\
def dbl(buf) {
    [buf[j] % 128 for j in 0..20]
}

def sum20_from(buf, i, acc) {
    if i >= 20 then acc else sum20_from(buf, i + 1, acc + (buf[i] % 128))
}

def sum20(buf) {
    sum20_from(buf, 0, 0)
}

fn calc_sum(src: n bytes, n: number) -> u64
    requires n == 20
    returns sum20(src)
    trace depends on n
{
    var acc: u64 := 0
    for i in 0..20
        maintains sum20(src) == sum20_from(src, i, acc)
        maintains acc <= 127 * i
    {
        acc := acc + (src[i] & 127)
    }
    return acc
}

fn fill_and_sum(out: 20 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires n == 20
    ensures out = dbl(src)
    returns sum20(src)
    trace depends on n
    stack 128
{
    for g in 0..4
        writes out[.. 5 * g] = dbl(src)
    {
        out[5 * g] := src[5 * g] & 127
        out[5 * g + 1] := src[5 * g + 1] & 127
        out[5 * g + 2] := src[5 * g + 2] & 127
        out[5 * g + 3] := src[5 * g + 3] & 127
        out[5 * g + 4] := src[5 * g + 4] & 127
    }
    return calc_sum(src, n)
}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory(prefix=f"v2_tc_{arch}_") as td:
                ode_p = os.path.join(td, "m.ode")
                out_o = os.path.join(td, "m.o")
                out_p = os.path.join(td, "m.proof")
                with open(ode_p, "w", encoding="utf-8") as f:
                    f.write(src)
                res = ode_audit.pack_verified(
                    ode_p, None, out_o, out_p, fn_name="fill_and_sum", target=arch, verifier="both"
                )
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"], f"{arch}: {res}")
                self.assertTrue(res["verifiers"]["verify2"]["ok"], f"{arch}: {res}")

    def test_02_adversarial_tailcall_forged_ensures_bypass_refused(self):
        """Forged tail call: caller promises `ensures out[0..4] = ...` but never writes `out`."""
        stmt_txt = """\
fn helper
i 0 7 .mov 64 (.reg .rax) (.imm 0x0)
i 7 8 .ret
arg a0 number
returns (num 0)
stack 0
fn caller
i 0 7 .mov 64 (.reg .rdi) (.imm 0x0)
i 7 12 .jmp helper
arg a0 out 4
arg a1 bytes a2
arg a2 number
atleast a2 4
below a2 5
disjoint a0 a1 1
returns (num 0)
ensures a0 (num 0) (num 4) (call f_zero (name a1))
stack 0
def f_zero p0 = (each (num 0) v0 (num 0) (num 4))
"""
        proof_txt = "for helper\nfor caller\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(X86_TAB, stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"odeverify unexpectedly accepted: {out_l}")
        self.assertIn("refused:", out_l)
        self.assertNotIn("no row of the table", out_l)
        self.assertNotEqual(
            rc_v, 0, f"SOUNDNESS BUG: ode-verify2 accepted forged tail-call ensures bypass: {out_v}"
        )

    def test_03_adversarial_tailcall_forged_returns_bypass_when_callee_ensures_refused(self):
        """Forged tail call: caller promises `returns 99`, tail-calls helper with `ensuresw` and no `returns`."""
        stmt_txt = """\
fn w_helper
i 0 2 .mov 32 (.reg .rax) (.mem .rsi 0x0)
i 2 4 .mov 32 (.mem .rdi 0x0) (.reg .rax)
i 4 5 .ret
arg a0 out 4
arg a1 fixed 4
hidden a1
ensuresw a0 (call bytes_of (call f_copy (name a1)))
stack 0
fn w_caller
i 0 5 .jmp w_helper
arg a0 out 4
arg a1 fixed 4
hidden a1
returns (num 99)
stack 0
def f_copy p0 = (call words (name p0))
"""
        proof_txt = "for w_helper\nfor w_caller\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(X86_TAB, stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"odeverify unexpectedly accepted: {out_l}")
        self.assertIn("w_caller", out_l)
        self.assertNotEqual(
            rc_v, 0, f"SOUNDNESS BUG: ode-verify2 accepted forged tail-call returns bypass: {out_v}"
        )
        self.assertIn("w_caller", out_v)

    def test_04_adversarial_trace_leak_through_plain_callee_returns_refused(self):
        """Trace-leak attack: caller passes hidden `a0` to `id(x) returns x`, then branches on result."""
        stmt_txt = """\
fn id_fn
i 0 3 .mov 64 (.reg .rax) (.reg .rdi)
i 3 4 .ret
arg a0 number
hidden a0
returns (name a0)
stack 0
fn leak_caller
i 0 5 .call id_fn
i 5 9 .cmp 64 (.reg .rax) (.imm 0x0)
i 9 11 .je 0x12
i 11 18 .mov 64 (.reg .rax) (.imm 0x1)
i 18 19 .ret
arg a0 number
hidden a0
stack 16
"""
        proof_txt = "for id_fn\nfor leak_caller\nt live\nt live\nt live\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(X86_TAB, stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"odeverify unexpectedly accepted: {out_l}")
        self.assertIn("trace", out_l)
        self.assertNotEqual(
            rc_v, 0, f"SOUNDNESS BUG: ode-verify2 accepted trace leak through plain callee: {out_v}"
        )
        self.assertIn("trace", out_v)

    def test_05_adversarial_plain_callee_clobbers_callee_saved_vec_refused(self):
        """AArch64 vector-preserve attack: plain helper omits `v8` from `keepsvec`, caller claims to keep `v8..v15`."""
        stmt_txt = """\
fn clobber_v8
machine arm64
i 0 4 .movi .x0 0x0
i 4 8 .ret
arg a0 number
keeps x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
keepsvec v9 v10 v11 v12 v13 v14 v15
returns (num 0)
stack 0
fn caller_v8
machine arm64
i 0 4 .sub_sp 16
i 4 8 .str64_sp .x30 0
i 8 12 .bl clobber_v8
i 12 16 .ldr64_sp .x30 0
i 16 20 .add_sp 16
i 20 24 .ret
arg a0 number
returns (num 0)
stack 16
"""
        proof_txt = "for clobber_v8\nfor caller_v8\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(ARM_TAB, stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"odeverify unexpectedly accepted: {out_l}")
        self.assertIn("vector", out_l)
        self.assertNotEqual(
            rc_v, 0, f"SOUNDNESS BUG: ode-verify2 ignored keeps_vec on plain callee: {out_v}"
        )
        self.assertIn("vector", out_v)

    def test_06_adversarial_tailcall_result_follows_trace_violation_refused(self):
        """Tail-call trace attack: caller promises result follows trace, tail-calls helper returning hidden `a0`."""
        stmt_txt = """\
fn id_hidden
i 0 3 .mov 64 (.reg .rax) (.reg .rdi)
i 3 4 .ret
arg a0 number
hidden a0
returns (name a0)
stack 0
fn leak_tail
i 0 5 .jmp id_hidden
arg a0 number
hidden a0
result r
stack 0
"""
        proof_txt = "for id_hidden\nfor leak_tail\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(X86_TAB, stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"odeverify unexpectedly accepted: {out_l}")
        self.assertIn("trace", out_l)
        self.assertNotEqual(
            rc_v,
            0,
            f"SOUNDNESS BUG: ode-verify2 accepted tail-call result_follows_trace violation: {out_v}",
        )
        self.assertIn("trace", out_v)

    def test_07_differential_mutation_sweep_lean_vs_verify2(self):
        """Every deterministic proof/statement mutation must yield identical verdicts in `odeverify` and `ode-verify2`."""
        src = """\
def sum_u8_from(buf, i, n, acc) {
    if i >= n then acc else sum_u8_from(buf, i + 1, n, acc + buf[i])
}

fn helper_sum(buf: n bytes, n: u64) -> u64
    requires n <= 16
    returns sum_u8_from(buf, 0, n, 0)
    trace depends on n
{
    var acc: u64 := 0
    for i in 0..n
        maintains sum_u8_from(buf, 0, n, 0) == sum_u8_from(buf, i, n, acc)
        maintains acc <= 255 * i
    {
        acc := acc + buf[i]
    }
    return acc
}

fn top_sum(buf: n bytes, n: u64) -> u64
    requires n <= 16
    returns sum_u8_from(buf, 0, n, 0)
    trace depends on n
{
    return helper_sum(buf, n)
}
"""
        for arch, tab in (("x86_64", X86_TAB), ("arm64", ARM_TAB)):
            with tempfile.TemporaryDirectory(prefix=f"v2_diff_{arch}_") as td:
                ode_p = os.path.join(td, "m.ode")
                out_o = os.path.join(td, "m.o")
                proof_p = os.path.join(td, "m.proof")
                with open(ode_p, "w", encoding="utf-8") as f:
                    f.write(src)
                res = ode_audit.pack_verified(
                    ode_p, None, out_o, proof_p, fn_name="top_sum", target=arch, verifier="both"
                )
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                # Re-extract exact statement + stripped proof via audit monkeypatch
                captured = {}
                orig_run = subprocess.run

                def _spy(cmd, *a, **kw):
                    if isinstance(cmd, list) and cmd and os.path.basename(cmd[0]) == "odeverify":
                        with open(cmd[2], "r", encoding="utf-8") as sf:
                            captured["stmt"] = sf.read()
                        with open(cmd[3], "r", encoding="utf-8") as pf:
                            captured["proof"] = pf.read()
                    return orig_run(cmd, *a, **kw)

                subprocess.run = _spy
                try:
                    ode_audit.audit_binary(out_o, proof_path=proof_p, verifier="odeverify")
                finally:
                    subprocess.run = orig_run
                base_stmt = captured["stmt"]
                base_proof = captured["proof"]

                # Clean baseline must agree (both rc == 0)
                (rc_l, out_l), (rc_v, out_v) = _run_both(tab, base_stmt, base_proof)
                self.assertEqual(rc_l, 0, out_l)
                self.assertEqual(rc_v, 0, out_v)

                # Deterministic adversarial mutations: both verifiers MUST agree (and refuse)
                plines = base_proof.splitlines()
                mutants = [
                    ("trailing_t_live", base_stmt, base_proof + "t live\n"),
                    ("truncate_half_proof", base_stmt, "\n".join(plines[: max(1, len(plines) // 2)]) + "\n"),
                    ("wrong_return_const", base_stmt.replace("returns (call ", "returns (num 12345) ; "), base_proof),
                    ("drop_hidden", base_stmt.replace("hidden a0\n", ""), base_proof),
                ]
                # Also drop each Farkas `q` line (first 3) to verify strict proof checking
                q_idxs = [i for i, l in enumerate(plines) if l.strip() == "q"][:3]
                for qi in q_idxs:
                    mutants.append(
                        (f"drop_q_{qi}", base_stmt, "\n".join(plines[:qi] + plines[qi + 1 :]) + "\n")
                    )
                for tag, st_m, pf_m in mutants:
                    if st_m == base_stmt and pf_m == base_proof:
                        continue
                    (ml, ol), (mv, ov) = _run_both(tab, st_m, pf_m)
                    self.assertEqual(
                        ml == 0,
                        mv == 0,
                        f"{arch} mutant `{tag}` DISAGREED: lean=({ml}, {ol!r}) vs verify2=({mv}, {ov!r})",
                    )
                    if tag != "drop_hidden":
                        self.assertNotEqual(ml, 0, f"{arch} mutant `{tag}` unexpectedly passed both!")


if __name__ == "__main__":
    unittest.main()
