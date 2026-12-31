"""Soundness & differential tests for the independent second verifier (`accord-verify-rust`).

Every test checks BOTH `accord-verify-lean` (Lean 4) and `accord-verify-rust` (Rust) on the exact
same statement and proof:
1. Positive regression: caller with `ensures` + `returns` ending in a tail call
   (`ct_base32_decode` pattern) must be `shown` by BOTH verifiers on x86-64 and arm64.
2. Adversarial soundness attacks (forged statements/proofs that `accord-verify-lean` refuses):
   - Forged tail call skipping caller byte-buffer `ensures`
   - Forged tail call skipping caller `returns` when the callee has an `ensures` of an array
   - Trace-leak attack passing a value kept out of the trace through a plain helper
     whose contract has `returns` and branching on its result
   - AArch64 callee-saved vector clobber through a plain helper that omits `v8`
   - Tail call returning a value kept out of the trace when caller promises a clean result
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

sys.path.insert(0, os.path.join(ROOT, "lang"))
import ode_audit
import ode_proof_view


HAVE_LEAN = os.path.isfile(os.path.join(HERE, ".lake", "build", "bin", "accord-verify-lean"))


def _bins():
    lean_bin = ode_audit._find_lean(None)
    v2_cmd = ode_audit._find_rust(None)
    return lean_bin, v2_cmd


def _run_both(stmt_txt, proof_txt):
    """What both verifiers say of a statement."""
    lean_bin, v2_cmd = _bins()
    with tempfile.TemporaryDirectory(prefix="v2_sound_") as td:
        sp = os.path.join(td, "test.stmt")
        pp = os.path.join(td, "test.proof")
        with open(sp, "w", encoding="utf-8") as f:
            f.write(stmt_txt)
        with open(pp, "w", encoding="utf-8") as f:
            f.write(proof_txt)
        args = ["--statement", sp, pp]
        rl = subprocess.run([lean_bin] + args, capture_output=True, text=True)
        rv = subprocess.run(v2_cmd + args, capture_output=True, text=True)
        return (rl.returncode, (rl.stdout + rl.stderr).strip()), (
            rv.returncode,
            (rv.stdout + rv.stderr).strip(),
        )


X86_TAB = os.path.join(ROOT, "core", "x86.tab")


@unittest.skipUnless(HAVE_LEAN, "requires built proof-core accord-verify-lean binary")
class Verify2SoundnessTests(unittest.TestCase):
    def test_01_tailcall_with_caller_ensures_dual_verified(self):
        """Caller with stride-5 `ensures out == ...` and scalar return ending in a tail call."""
        src = """spec fn dbl(buf: []u8) -> [20]u8 {
    [u8(buf[j] % 128) for j in 0..20]
}

spec fn sum20_from(buf: []u8, i: nat, acc: nat) -> nat
    decreases 20 - i
{
    if i >= 20 { acc } else { sum20_from(buf, i + 1, acc + (buf[i] % 128)) }
}

spec fn sum20(buf: []u8) -> nat {
    sum20_from(buf, 0, 0)
}

fn calc_sum(src: []u8) -> u64
    requires src.len == 20
    ensures result == sum20(src)
{
    var acc: u64 := 0
    for i in 0..20
        invariant sum20(src) == sum20_from(src, i, acc), acc <= 127 * i
    {
        acc := acc + (src[i] & 127)
    }
    return acc
}

extern "C" fn fill_and_sum(out dst: [20]u8, src: []u8) -> u64
    requires src.len == 20
    ensures dst == dbl(src), result == sum20(src)
    stack(128)
{
    for g in 0..4
        invariant dst[..5 * g] == dbl(src)[..5 * g]
    {
        dst[5 * g] := src[5 * g] & 127
        dst[5 * g + 1] := src[5 * g + 1] & 127
        dst[5 * g + 2] := src[5 * g + 2] & 127
        dst[5 * g + 3] := src[5 * g + 3] & 127
        dst[5 * g + 4] := src[5 * g + 4] & 127
    }
    return calc_sum(src)
}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory(prefix=f"v2_tc_{arch}_") as td:
                ode_p = os.path.join(td, "m.ode")
                out_o = os.path.join(td, "m.o")
                with open(ode_p, "w", encoding="utf-8") as f:
                    f.write(src)
                res = ode_audit.pack_verified(
                    ode_p, out_o, fn_name="fill_and_sum", target=arch, verifier="both"
                )
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertTrue(res["verifiers"]["lean"]["ok"], f"{arch}: {res}")
                self.assertTrue(res["verifiers"]["rust"]["ok"], f"{arch}: {res}")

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
ask (bin >= (name a2) (num 4))
ask (bin < (name a2) (num 5))
disjoint a0 a1 1
returns (num 0)
ensures a0 (num 0) (num 4) (call f_zero (name a1))
stack 0
def f_zero p0 = (each (num 0) v0 (num 0) (num 4))
"""
        proof_txt = "for helper\nfor caller\nt value\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean unexpectedly accepted: {out_l}")
        self.assertIn("refused:", out_l)
        self.assertNotIn("no row of the table", out_l)
        self.assertNotEqual(
            rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted forged tail-call ensures bypass: {out_v}"
        )

    def test_03_adversarial_tailcall_forged_returns_bypass_when_callee_ensures_refused(self):
        """Forged tail call: caller promises `returns 99`, tail-calls a helper with an `ensures` and no `returns`."""
        stmt_txt = """\
fn w_helper
i 0 2 .mov 32 (.reg .rax) (.mem .rsi 0x0)
i 2 4 .mov 32 (.mem .rdi 0x0) (.reg .rax)
i 4 5 .ret
arg a0 out 4
arg a1 bytes 4
hidden a1
ensures a0 (num 0) (num 4) (call f_copy (name a1))
stack 0
fn w_caller
i 0 5 .jmp w_helper
arg a0 out 4
arg a1 bytes 4
hidden a1
returns (num 99)
stack 0
def f_copy p0 = (name p0)
"""
        proof_txt = "for w_helper\nt value\nfor w_caller\nt value\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean unexpectedly accepted: {out_l}")
        self.assertIn("w_caller", out_l)
        self.assertNotEqual(
            rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted forged tail-call returns bypass: {out_v}"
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
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean unexpectedly accepted: {out_l}")
        self.assertIn("trace", out_l)
        self.assertNotEqual(
            rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted trace leak through plain callee: {out_v}"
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
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean unexpectedly accepted: {out_l}")
        self.assertIn("vector", out_l)
        self.assertNotEqual(
            rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust ignored keeps_vec on plain callee: {out_v}"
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
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean unexpectedly accepted: {out_l}")
        self.assertIn("trace", out_l)
        self.assertNotEqual(
            rc_v,
            0,
            f"SOUNDNESS BUG: accord-verify-rust accepted tail-call result_follows_trace violation: {out_v}",
        )
        self.assertIn("trace", out_v)

    # ------------------------------------------------------------------
    # Audit 2026-12-02: 13 concrete soundness & divergence exploit tests
    # ------------------------------------------------------------------

    def test_08_mem64_return_address_overwrite_and_oob_stack_refused(self):
        """C1/#1: Zero-stack function writing `[rsp + 0]` (return address) MUST be refused."""
        stmt_txt = """\
fn smash
i 0 4 .mov 64 (.mem .rsp 0) (.reg .rdi)
i 4 5 .ret
arg a number
stack 0
"""
        proof_txt = "for smash\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted return-addr overwrite: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted [rsp+0] overwrite: {out_v}")

    def test_09_mem64_overlapping_unaligned_stack_store_invalidates_cell(self):
        """C1/#2: Store at `[rsp + 4]` overlaps `[rsp + 0]` and MUST invalidate stale cell."""
        stmt_txt = """\
fn stale_overlap
i 0 4 .sub 64 (.reg .rsp) (.imm 16)
i 4 8 .mov 64 (.mem .rsp 0) (.reg .rdi)
i 8 12 .mov 64 (.mem .rsp 4) (.reg .rsi)
i 12 16 .mov 64 (.reg .rax) (.mem .rsp 0)
i 16 20 .add 64 (.reg .rsp) (.imm 16)
i 20 21 .ret
arg a number
arg b number
returns (name a)
stack 16
"""
        proof_txt = "for stale_overlap\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted overlapping stale cell: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust kept stale overlapping cell: {out_v}")

    def test_10_a_byte_written_hides_the_words_at_entry(self):
        """C2: after a byte store to an inout run a word load must not give the words that were there at entry."""
        stmt_txt = """\
fn stale_intact
i 0 4 .mov 8 (.mem .rdi 0) (.imm 65)
i 4 8 .xloadu 0 .rdi 0
i 8 12 .xstoreu .rsi 0 0
i 12 13 .ret
arg io inout 16
arg o out 16
ensures o (num 0) (num 16) (name io)
stack 0
"""
        proof_txt = "for stale_intact\nt words\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted the words at entry after a mem8 store: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust kept the words at entry after a mem8 store: {out_v}")

    def test_11_post_call_clears_stale_xmm_vec_register(self):
        """C3/#3: Plain call with default x86-64 ABI (no keepsvec) MUST clear caller's symbolic `st.vec[0]`."""
        stmt_txt = """\
fn clob_xmm0
i 0 1 .ret
keeps rbx rbp r12 r13 r14 r15 rdi
stack 0
fn caller_vec
i 0 4 .xloadu 0 .rsi 0
i 4 9 .call clob_xmm0
i 9 13 .xstoreu .rdi 0 0
i 13 14 .ret
arg dst out 16
arg src bytes 16
ensures dst (num 0) (num 16) (name src)
stack 8
"""
        proof_txt = "for clob_xmm0\nfor caller_vec\nt words\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted stale xmm0 across call: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust kept stale xmm0 across call: {out_v}")

    def test_12_post_call_clears_low_clean_trace_leak(self):
        """C3: Call returning hidden `rax` MUST clear `low_clean` on `rax` so `movzx` cannot leak it."""
        stmt_txt = """\
fn id_hidden
i 0 3 .mov 64 (.reg .rax) (.reg .rdi)
i 3 4 .ret
arg x number
hidden x
returns (name x)
stack 0
fn leak_low
i 0 3 .mov 8 (.reg .rax) (.imm 0)
i 3 8 .call id_hidden
i 8 11 .movzx8 .rcx (.reg .rax)
i 11 14 .cmp 64 (.reg .rcx) (.imm 0)
i 14 16 .je 17
i 16 17 .ret
i 17 18 .ret
arg s number
hidden s
stack 8
"""
        proof_txt = "for id_hidden\nfor leak_low\nt live\nt neq\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted post-call low_clean leak: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust kept low_clean across call: {out_v}")

    def test_13_select_clears_low_clean_and_refuses_rsp_dst(self):
        """C4/#7: `cmove` into hidden reg MUST clear `low_clean`, and `cmove rsp, ...` MUST be refused."""
        # (a) low_clean trace leak via cmove
        stmt_low = """\
fn leak_cmov_low
i 0 3 .mov 8 (.reg .rax) (.imm 0)
i 3 6 .cmp 64 (.reg .rdi) (.imm 0)
i 6 10 .cmove .rax .rsi
i 10 13 .movzx8 .rcx (.reg .rax)
i 13 16 .cmp 64 (.reg .rcx) (.imm 0)
i 16 18 .je 19
i 18 19 .ret
i 19 20 .ret
arg pub number
arg sec number
hidden sec
stack 0
"""
        proof_low = "for leak_cmov_low\nt live\nt neq\nt live\nt neq\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_low, proof_low)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted cmov low_clean leak: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust kept low_clean across cmov: {out_v}")

        # (b) select into rsp MUST be refused even when rsp is later restored to entry rsp
        stmt_sp = """\
fn noop
i 0 1 .ret
keeps rdx
stack 0
fn cmov_sp
i 0 3 .mov 64 (.reg .rdx) (.reg .rsp)
i 3 7 .mov 64 (.reg .rsi) (.reg .rsp)
i 7 11 .sub 64 (.reg .rsi) (.imm 16)
i 11 14 .cmp 64 (.reg .rdi) (.imm 0)
i 14 18 .cmove .rsp .rsi
i 18 23 .call noop
i 23 26 .mov 64 (.reg .rsp) (.reg .rdx)
i 26 27 .ret
arg s number
hidden s
stack 24
"""
        proof_sp = "for noop\nfor cmov_sp\nt live\nt neq\n"
        (rc_l2, out_l2), (rc_v2, out_v2) = _run_both(stmt_sp, proof_sp)
        self.assertNotEqual(rc_l2, 0, f"accord-verify-lean accepted cmove into rsp: {out_l2}")
        self.assertNotEqual(rc_v2, 0, f"SOUNDNESS BUG: accord-verify-rust accepted cmove into rsp + marked-SP call: {out_v2}")

    def test_14_call_expr_clean_refuses_has_select_bypass(self):
        """C5/#8: `call_expr_clean` MUST NOT substitute path-local constants when caller contains `select`."""
        stmt_txt = """\
fn branch_on_x
i 0 3 .cmp 64 (.reg .rdi) (.imm 0)
i 3 5 .je 6
i 5 6 .ret
i 6 7 .ret
arg x number
hidden x
traceexpr (name x)
stack 0
fn caller_sel
i 0 3 .cmp 64 (.reg .rdx) (.imm 0)
i 3 7 .cmove .rdi .rsi
i 7 12 .call branch_on_x
i 12 13 .ret
arg a number
arg b number
arg s number
hidden s
stack 8
"""
        proof_txt = (
            "for branch_on_x\nclear 0 rdi (name x)\nt live\nt neq\n"
            "for caller_sel\nt live\nt neq\n"
        )
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted call_expr_clean with select: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust bypassed hasSelect in call_expr_clean: {out_v}")

    def test_15_non_plain_call_discharges_requires(self):
        """C6/#6: Non-plain callee with `requires` MUST NOT skip `requires` check at call site."""
        stmt_txt = """\
def id4 x = (name x)
fn copy_if_zero
i 0 4 .xloadu 0 .rsi 0
i 4 8 .xstoreu .rdi 0 0
i 8 9 .ret
arg o out 16
arg s bytes 16
arg mode number
hidden s
requires (bin == (name mode) (num 0))
ensures o (num 0) (num 16) (call id4 (name s))
stack 0
fn caller_bad
i 0 7 .mov 64 (.reg .rdx) (.imm 1)
i 7 12 .call copy_if_zero
i 12 13 .ret
arg o out 16
arg s bytes 16
hidden s
ensures o (num 0) (num 16) (call id4 (name s))
stack 8
"""
        proof_txt = "for copy_if_zero\nt words\nfor caller_bad\nt value\nt value\n"
        _, (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust skipped `requires` on non-plain callee: {out_v}")

        # Exercise the call itself, not just refusal to parse a raw source
        # precondition or a vector instruction with no feature attached.
        import prove
        call = (stmt_txt.replace('requires (bin == (name mode) (num 0))', 'ask (bin <= (name mode) (num 0))')
                .replace(' .xloadu', ' needs=avx .xloadu').replace(' .xstoreu', ' needs=avx .xstoreu')
                .replace('hidden s', 'needs avx\nhidden s'))
        with tempfile.TemporaryDirectory() as td:
            sp, pp = os.path.join(td, "c.stmt"), os.path.join(td, "c.pf")
            with open(sp, "w") as f_s: f_s.write(call.replace('(.imm 1)', '(.imm 0)'))
            done = []
            for idx, sym in enumerate(("copy_if_zero", "caller_bad")):
                later = [f"for {o}" for o in ("copy_if_zero", "caller_bad")[idx + 1:]]
                done, _, _ = prove._prove_one_function(sym, "", sp, pp, done, later, prove.EFFORTS, prove.ode.Spec(""), prove.REGISTERS)
            call_pf = "\n".join(done) + "\n"
        for mode in (0, 1):
            for rc, msg in _run_both(call.replace('(.imm 1)', f'(.imm {mode})'), call_pf):
                self.assertEqual(rc, mode, msg)

    def test_16_calling_conv_validation_rsp_dup_retreg_keepsvec(self):
        """C7/#5/#20: Malformed `argregs rsp`, duplicate `argregs`, `retreg` in `keeps`, bad `keepsvec` MUST refuse."""
        cases = [
            ("argregs_rsp", "fn bad\ni 0 3 .mov 64 (.reg .rax) (.reg .rsp)\ni 3 4 .ret\narg x number\nargregs rsp\nreturns (name x)\nstack 0\n"),
            ("argregs_dup", "fn bad\ni 0 1 .ret\narg x number\narg y number\nargregs rdi rdi\nstack 0\n"),
            ("keeps_retreg", "fn bad\ni 0 3 .mov 64 (.reg .rax) (.reg .rdi)\ni 3 4 .ret\narg x number\nreturns (name x)\nretreg rax\nkeeps rax\nstack 0\n"),
            ("bad_keepsvec", "fn bad\ni 0 1 .ret\nkeepsvec bogus99\nstack 0\n"),
        ]
        for tag, st_t in cases:
            (rc_l, out_l), (rc_v, out_v) = _run_both(st_t, "for bad\n")
            self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted {tag}: {out_l}")
            self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted {tag}: {out_v}")

    def test_17_numeric_fn_name_cannot_hijack_internal_jump(self):
        """C8: A numeric function name `fn 5` MUST NOT hijack internal `jmp 5` as a tail call."""
        stmt_txt = """\
fn 5
i 0 1 .ret
stack 0
fn hijacked
i 0 2 .jmp 5
i 5 9 .mov 64 (.mem .rsp 0) (.reg .rdi)
i 9 10 .ret
arg a number
stack 0
"""
        proof_txt = "for 5\nfor hijacked\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(stmt_txt, proof_txt)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted numeric fn hijack: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust let numeric fn hijack jmp: {out_v}")

    def test_18_negative_stack_negative_below_negative_sexpr_num_refused(self):
        """H1/#14/M1: Negative `stack`, negative `below`, and negative `(num -k)` MUST be refused."""
        cases = [
            ("neg_stack", "fn bad\ni 0 1 .ret\nstack -16\n"),
            ("neg_below", "fn bad\ni 0 1 .ret\narg a number\nbelow a -1\nstack 0\n"),
            ("neg_num", "fn bad\ni 0 7 .mov 64 (.reg .rax) (.imm 0)\ni 7 8 .ret\nreturns (bin + (num -1) (num 1))\nstack 0\n"),
        ]
        for tag, st_t in cases:
            (rc_l, out_l), (rc_v, out_v) = _run_both(st_t, "for bad\n")
            self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted {tag}: {out_l}")
            self.assertNotEqual(rc_v, 0, f"DIVERGENCE/SOUNDNESS BUG: accord-verify-rust accepted {tag}: {out_v}")

    def test_19_parser_strictness_dup_pc_dup_def_bad_machine_ghost_proof(self):
        """H2/H5/#11/#12/#13/#17: Duplicate PC, duplicate def, bad machine, extra proof section MUST refuse."""
        cases = [
            ("dup_pc", "fn bad\ni 0 1 .ret\ni 0 4 .mov 64 (.mem .rsp 0) (.reg .rdi)\nstack 0\n", "for bad\n"),
            ("dup_def", "def f x = (num 1)\ndef f x = (num 2)\nfn bad\ni 0 7 .mov 64 (.reg .rax) (.imm 2)\ni 7 8 .ret\nreturns (call f (num 0))\nstack 0\n", "for bad\n"),
            ("bad_machine", "fn bad\nmachine aarch64\ni 0 1 .ret\nstack 0\n", "for bad\n"),
            ("ghost_proof", "fn bad\ni 0 1 .ret\nstack 0\n", "for bad\nfor ghost\n"),
        ]
        for tag, st_t, pf_t in cases:
            (rc_l, out_l), (rc_v, out_v) = _run_both(st_t, pf_t)
            if tag in ("bad_machine", "ghost_proof"):
                self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted {tag}: {out_l}")
            self.assertNotEqual(rc_v, 0, f"DIVERGENCE BUG: accord-verify-rust accepted {tag}: {out_v}")
            if tag in ("dup_pc", "dup_def"):
                self.assertNotEqual(rc_l, 0, f"DIVERGENCE BUG: accord-verify-lean accepted {tag}: {out_l}")

    def test_20_constant_sp_settle_oob_and_lean_reader_eof_and_cross_isa_reg(self):
        """H4/#10/#18/#21: OOB constant `sp`, open Lean proof at EOF, and cross-ISA `argregs x0` MUST refuse."""
        # (a) constant sp > 0 during execution (add rsp, 8; sub rsp, 8)
        st_sp = "fn bad_sp\ni 0 4 .add 64 (.reg .rsp) (.imm 8)\ni 4 8 .sub 64 (.reg .rsp) (.imm 8)\ni 8 9 .ret\nstack 0\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(st_sp, "for bad_sp\n")
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted sp > 0: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted sp > 0: {out_v}")

        # (b) arithmetic proof group left open at EOF (Lean Reader.lean:Job.finish bug #18)
        st_ok = "fn ok\ni 0 1 .ret\nstack 0\n"
        pf_eof = "for ok\np 0\ns 0 1 0 1 1\n"
        (rc_l2, out_l2), (rc_v2, out_v2) = _run_both(st_ok, pf_eof)
        self.assertNotEqual(rc_l2, 0, f"LEAN READER BUG: accord-verify-lean ignored open proof at EOF: {out_l2}")
        self.assertNotEqual(rc_v2, 0, f"accord-verify-rust ignored open proof at EOF: {out_v2}")

        # (c) x86-64 function with arm64 register name `argregs x0` (Lean Reader.lean bug #21)
        st_x0 = "fn bad_isa\ni 0 1 .ret\narg a number\nargregs x0\nstack 0\n"
        (rc_l3, out_l3), (rc_v3, out_v3) = _run_both(st_x0, "for bad_isa\n")
        self.assertNotEqual(rc_l3, 0, f"LEAN READER BUG: accord-verify-lean accepted arm64 reg `x0` on x86-64: {out_l3}")
        self.assertNotEqual(rc_v3, 0, f"accord-verify-rust accepted arm64 reg `x0` on x86-64: {out_v3}")

    def test_21_bogus_dead_branch_refutation_refused(self):
        """Claiming `t dead` without a valid refutation on a LIVE conditional branch MUST refuse."""
        st_jmp = (
            "fn bad_dead\n"
            "arg a number\n"
            "i 0 4 .cmp 64 (.reg .rdi) (.imm 5)\n"
            "i 4 6 .jb 10\n"
            "i 6 10 .mov 64 (.reg .rax) (.imm 1)\n"
            "i 10 11 .ret\n"
            "returns (num 1)\n"
            "stack 0\n"
        )
        for tag, pf_bad in (
            ("missing_refute", "for bad_dead\nt dead\nt live\n"),
            ("bogus_refute", "for bad_dead\nt dead\np 0\nq\nt live\n"),
        ):
            (rc_l, out_l), (rc_v, out_v) = _run_both(st_jmp, pf_bad)
            self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted {tag} `t dead`: {out_l}")
            self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted {tag} `t dead`: {out_v}")

    def test_22_loop_backedge_mark_monotonicity_refused(self):
        """A register clean on first loop arrival that becomes marked on the back-edge MUST refuse."""
        st_loop = (
            "fn bad_mark_loop\n"
            "arg n number\n"
            "arg h number\n"
            "hidden h\n"
            "i 0 4 .mov 64 (.reg .rax) (.imm 0)\n"
            "i 4 8 .cmp 64 (.reg .rdi) (.imm 1)\n"
            "i 8 10 .jb 24\n"
            "i 10 14 .mov 64 (.reg .rax) (.reg .rsi)\n"
            "i 14 18 .sub 64 (.reg .rdi) (.imm 1)\n"
            "i 18 24 .jmp 4\n"
            "i 24 25 .ret\n"
            "stack 0\n"
        )
        pf_loop = (
            "for bad_mark_loop\n"
            "place 4\n"
            "name k rdi\n"
            "keep rsp rsi rbx rbp r12 r13 r14 r15\n"
            "decreases (name k)\n"
            "t live\n"
            "t live\n"
        )
        (rc_l, out_l), (rc_v, out_v) = _run_both(st_loop, pf_loop)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted mark-laundering back-edge: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted mark-laundering back-edge: {out_v}")

    def test_23_marked_sp_at_return_refused(self):
        """A function whose `rsp` numerically equals entry `rsp` but carries a hidden mark MUST refuse at `ret`."""
        st_sp_mk = (
            "fn bad_sp_mark\n"
            "arg h number\n"
            "hidden h\n"
            "i 0 4 .and 64 (.reg .rdi) (.imm 0)\n"
            "i 4 8 .add 64 (.reg .rsp) (.reg .rdi)\n"
            "i 8 9 .ret\n"
            "stack 0\n"
        )
        (rc_l, out_l), (rc_v, out_v) = _run_both(st_sp_mk, "for bad_sp_mark\n")
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted marked rsp at ret: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted marked rsp at ret: {out_v}")

    def test_24_call_exceeds_stack_budget_refused(self):
        """A caller whose remaining stack budget is smaller than callee `stack` + return slot MUST refuse."""
        st_stk = (
            "fn deep\n"
            "i 0 1 .ret\n"
            "stack 32\n"
            "fn caller\n"
            "i 0 5 .call deep\n"
            "i 5 6 .ret\n"
            "stack 16\n"
        )
        (rc_l, out_l), (rc_v, out_v) = _run_both(st_stk, "for deep\nfor caller\n")
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted stack budget overflow on call: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted stack budget overflow on call: {out_v}")

    def test_call_stack_scales(self):
        # The fixed part alone can cover the call. In that case the
        # caller and callee need not use the same kind of growth.
        for scale, other in (('stackbits', 'stacklin'), ('stacklin', 'stackbits')):
            stmt = (
                'fn small\narg x number\ni 0 1 .ret\nstack 8\n'
                f'{scale} 16 x 0 1\n'
                'fn caller\narg n number\ni 0 5 .mov 64 (.reg .rdi) (.imm 1)\n'
                'i 5 10 .call small\ni 10 11 .ret\nstack 32\n'
            )
            proof = 'for small\nfor caller\n'
            for term in ('', f'{other} 7 n 0 1\n'):
                with self.subTest(scale=scale, term=term):
                    for code, why in _run_both(stmt + term, proof):
                        self.assertEqual(code, 0, why)
                    for code, why in _run_both(stmt.replace('stack 32', 'stack 31') + term, proof):
                        self.assertNotEqual(code, 0, why)

    def test_stack_bits_cover_the_full_register(self):
        proof = 'for deep\nfor caller\n'
        # From the largest input, bits(n) can be 64. Ordinary calls
        # push the return address as well as using the child's budget.
        child = 'fn deep\narg x number\ni 0 1 .ret\nstack 0\nstackbits 1 x 0 1\n'
        caller = 'fn caller\narg n number\ni 0 5 .call deep\ni 5 6 .ret\n'
        for amount in (71, 72):
            for code, why in _run_both(child + caller + f'stack {amount}\n', proof):
                self.assertEqual(code == 0, amount == 72, why)
        # Invert the bound too. One byte over 64 steps can never fit.
        # The large request must stop before forming an enormous power.
        for amount in (56, 57, 9223372036854775807):
            stmt = (f'fn deep\ni 0 1 .ret\nstack {amount}\n' + caller +
                    'ask (bin >= (name n) (num 9223372036854775808))\nstack 0\nstackbits 1 n 0 1\n')
            for code, why in _run_both(stmt, proof):
                self.assertEqual(code == 0, amount == 56, why)

    def test_one_bit_between_the_two_stack_terms(self):
        # An argument below 8 needs at most three bits. At n = 43,
        # (n - 3) / 5 first has four bits. The difference buys the call.
        for low, high, fits in ((43, 8, True), (42, 8, False), (43, 9, False)):
            with self.subTest(low=low, high=high):
                stmt = ('fn small\narg x number\ni 0 1 .ret\nstack 8\nstackbits 8 x 0 1\n'
                        'fn caller\narg n number\narg m number\n'
                        f'ask (bin >= (name n) (num {low}))\nask (bin < (name m) (num {high}))\n'
                        'i 0 3 .mov 64 (.reg .rdi) (.reg .rsi)\n'
                        'i 3 8 .call small\ni 8 9 .ret\nstack 8\nstackbits 8 n 3 5\n')
                for code, why in _run_both(stmt, 'for small\nfor caller\n'):
                    self.assertEqual(code == 0, fits, why)

    def test_one_stack_expression(self):
        # A second entry must not replace the first or let the two
        # readers take different terms from the same statement.
        prefix = 'fn f\narg n number\ni 0 1 .ret\nstack 0\n'
        for a, b in (('stackbits', 'stacklin'), ('stacklin', 'stackbits'),
                     ('stackbits', 'stackbits'), ('stacklin', 'stacklin')):
            with self.subTest(a=a, b=b):
                stmt = prefix + f'{a} 16 n 0 1\n{b} 32 n 0 1\n'
                for code, why in _run_both(stmt, 'for f\n'):
                    self.assertNotEqual(code, 0, why)
        for more in ('stack 8\n', 'fndecreases n\nfndecreases n\n'):
            with self.subTest(more=more):
                for code, why in _run_both(prefix + more, 'for f\n'):
                    self.assertNotEqual(code, 0, why)

    def test_25_zero_length_out_mem8_store_refused(self):
        """A byte store into a zero-length `out 0` buffer MUST refuse (no `0usize - 1` underflow)."""
        st_z = (
            "fn zero_out\n"
            "arg dst out 0\n"
            "i 0 4 .mov 8 (.mem .rdi 0) (.imm 0)\n"
            "i 4 5 .ret\n"
            "stack 0\n"
        )
        (rc_l, out_l), (rc_v, out_v) = _run_both(st_z, "for zero_out\n")
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted mem8 store to out 0: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted mem8 store to out 0: {out_v}")

    def test_26_stack_budget_i64_wraparound_call_refused(self):
        """Calling a `stack 9223372036854775807` callee from a `stack 0` caller MUST refuse (no i64 wraparound)."""
        st_wrap = (
            "fn huge_stack\n"
            "i 0 1 .ret\n"
            "stack 9223372036854775807\n"
            "fn caller\n"
            "i 0 5 .call huge_stack\n"
            "i 5 6 .ret\n"
            "stack 0\n"
        )
        (rc_l, out_l), (rc_v, out_v) = _run_both(st_wrap, "for huge_stack\nfor caller\n")
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted i64-wrap stack overflow call: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted i64-wrap stack overflow call: {out_v}")

    def test_27_weval_huge_each_dos_refused_fast(self):
        """Unbounded `(each ... 0 9223372036854775807)` in `weval` MUST refuse cleanly without OOM/hang."""
        st_dos = (
            "def boom () (each (num 0) i (num 0) (num 9223372036854775807))\n"
            "fn bad_each\n"
            "arg dst out 4\n"
            "i 0 4 .mov 64 (.reg .rax) (.imm 0)\n"
            "i 4 8 .mov 32 (.mem .rdi 0) (.reg .rax)\n"
            "i 8 9 .ret\n"
            "ensuresw dst (call boom (list))\n"
            "stack 0\n"
        )
        with tempfile.TemporaryDirectory() as td:
            sp = os.path.join(td, "dos.stmt")
            pp = os.path.join(td, "dos.proof")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(st_dos)
            with open(pp, "w", encoding="utf-8") as f:
                f.write("for bad_each\n")
            _, v2_cmd = _bins()
            rv = subprocess.run(v2_cmd + ["--statement", sp, pp], capture_output=True, text=True)
            self.assertNotEqual(rv.returncode, 0, f"accord-verify-rust accepted huge each: {rv.stdout}{rv.stderr}")
            self.assertGreater(rv.returncode, 0, f"accord-verify-rust crashed by signal ({rv.returncode}) on huge each")

    def test_28_huge_out_offset_wraparound_refused(self):
        """A 4-byte store at `out + (2^64 - 4)` MUST refuse without `c + 4` usize wraparound."""
        st_hi = (
            "fn hi_off\n"
            "arg dst out 4\n"
            "i 0 4 .cmp 64 (.reg .rdi) (.imm 0)\n"
            "i 4 6 .ja 22\n"
            "i 6 10 .mov 64 (.reg .rax) (.imm 9223372036854775806)\n"
            "i 10 14 .add 64 (.reg .rdi) (.reg .rax)\n"
            "i 14 18 .add 64 (.reg .rdi) (.reg .rax)\n"
            "i 18 22 .mov 32 (.mem .rdi 0) (.reg .rax)\n"
            "i 22 23 .ret\n"
            "stack 0\n"
        )
        (rc_l, out_l), (rc_v, out_v) = _run_both(st_hi, "for hi_off\nt live\nt live\n")
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted wraparound store offset: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted wraparound store offset: {out_v}")

    def test_29_marked_pointer_arg_to_callee_refused(self):
        """Passing a pointer register marked by a hidden value to a callee MUST be refused."""
        st_ptr = (
            "fn sink_ptr\n"
            "arg p bytes 4\n"
            "hidden p\n"
            "i 0 1 .ret\n"
            "stack 0\n"
            "fn leak_ptr\n"
            "arg p bytes 4\n"
            "arg s number\n"
            "hidden p\n"
            "hidden s\n"
            "i 0 4 .cmp 64 (.reg .rsi) (.imm 0)\n"
            "i 4 8 .cmove .rdi .rdi\n"
            "i 8 13 .call sink_ptr\n"
            "i 13 14 .ret\n"
            "stack 8\n"
        )
        pr_ptr = "for sink_ptr\nfor leak_ptr\nt live\nt neq\n"
        (rc_l, out_l), (rc_v, out_v) = _run_both(st_ptr, pr_ptr)
        self.assertNotEqual(rc_l, 0, f"accord-verify-lean accepted marked pointer arg to callee: {out_l}")
        self.assertNotEqual(rc_v, 0, f"SOUNDNESS BUG: accord-verify-rust accepted marked pointer arg to callee: {out_v}")
        self.assertIn("pointer arg", out_v)

    def test_30_one_section_per_function_even_without_steps(self):
        for body in ('i 0 1 .ret\n', 'machine arm64\ni 0 4 .ret\n'):
            st = ''.join('fn ' + name + '\n' + body + 'stack 0\n' for name in ('f', 'g'))
            with self.subTest(body=body, proof='both'):
                for rc, msg in _run_both(st, 'for g\nfor f\n'):
                    self.assertEqual(rc, 0, msg)
                    self.assertTrue(msg.startswith('shown'), msg)
            for statement, proof, why in (
                ('', '', 'statement has no function'),
                (st, '', 'no proof section `for f`'),
                (st, 'for f\n', 'no proof section `for g`'),
                (st, 'for g\n', 'no proof section `for f`'),
                (st, 'for f\nfor g\nfor f\n', 'duplicate `for f`'),
            ):
                with self.subTest(body=body, proof=proof, why=why):
                    for rc, msg in _run_both(statement, proof):
                        self.assertNotEqual(rc, 0, msg)
                        self.assertIn(why, msg)

    def test_31_producer_requires_sections_for_exactly_the_requested_scope(self):
        driver = os.path.join(HERE, '.lake', 'build', 'bin', 'odeprove')
        with tempfile.TemporaryDirectory() as td:
            st, pf = (os.path.join(td, name) for name in ('case.statement', 'case.proof'))
            with open(st, 'w') as f:
                f.write('fn f\ni 0 1 .ret\nstack 0\nfn g\ni 0 1 .ret\nstack 0\n')
            for head, target, missing in [('for g\n', True, None), ('for g\n', False, 'f'),
                                          ('for f\n', True, 'g'), ('for f\nfor g\n', False, None)]:
                with open(pf, 'w') as f:
                    f.write(head)
                only = ['--only'] if target else []
                modes = [(['--locate'] + (only + ['g'] if target else []), []), (only, ['g'])]
                if target:
                    modes.append((['--outline', 'g', '-'], []))
                for flags, args in modes:
                    with self.subTest(head=head, flags=flags):
                        r = subprocess.run([driver, *flags, X86_TAB, st, pf, *args], input='',
                                           capture_output=True, text=True)
                        if missing:
                            self.assertNotEqual(r.returncode, 0, r.stdout)
                            self.assertIn(f'no proof section `for {missing}`', r.stdout)
                        else:
                            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                            self.assertIn('items 0' if '--outline' in flags else 'shown', r.stdout)

    def test_32_direct_call_uses_its_own_contract_only_with_a_measure(self):
        import re
        with open(os.path.join(ROOT, 'docs', 'QUICKSTART.md')) as f:
            source, = (s for s in re.findall(r'```ode\n(.*?)```', f.read(), re.S) if 'fn rec_all_zero(' in s)
        for target, op in [('arm64', '.bl'), ('x86_64', '.call')]:
            with self.subTest(target=target), tempfile.TemporaryDirectory() as td:
                src, obj = (os.path.join(td, 'rec.'+ext) for ext in ('ode', 'o'))
                with open(src, 'w') as f:
                    f.write(source)
                report = ode_audit.pack_verified(src, obj, fn_name='rec_all_zero',
                                                 target=target, verifier='both')
                self.assertEqual(report['verdict'], 'shown', report['errors'])
                name = report['symbol']
                rows, proof = ode_proof_view.statement_of(obj)
                self.assertTrue(any(r.endswith(' '+op+' '+name) for r in rows))
                measure, = (r for r in rows if r.startswith('fndecreases '))
                proof = '\n'.join(proof)+'\n'
                for rc, msg in _run_both('\n'.join(rows)+'\n', proof):
                    self.assertEqual(rc, 0, msg)
                rows.remove(measure)
                for (rc, msg), reason in zip(_run_both('\n'.join(rows)+'\n', proof),
                                              ('not a function shown before', 'has not been verified')):
                    self.assertEqual(rc, 1, msg)
                    self.assertIn(reason, msg)
                    self.assertIn(name, msg)

    def test_33_named_result_second_pass_on_both_targets(self):
        for move, src, other in (
            ('i 0 3 .mov 64 (.reg .rax) (.reg .rsi)\ni 3 4 .ret', '.rsi', '.rdi'),
            ('machine arm64\ni 0 4 .mov .x0 .x1\ni 4 8 .ret', '.x1', '.x0'),
        ):
            st = f'fn f\n{move}\narg a0 number\narg a1 number\nstack 0\nhidden a0\nresult r\nresultdep a0\n'
            for variant, reason in [(st, None), (st.replace(src, other), 'returned value may depend'),
                                    (st.replace('resultdep a0', 'resultdep a1'), 'must be a subset'),
                                    (st + st, 'two functions are named')]:
                with self.subTest(move=move, reason=reason):
                    for rc, msg in _run_both(variant, 'for f\n'):
                        if reason is None:
                            self.assertEqual(rc, 0, msg)
                        else:
                            self.assertNotEqual(rc, 0, msg)
                            self.assertIn(reason, msg)

    def test_34_strict_scalar_let_lean_and_rust_parity(self):
        """Strict lexical `let` in `sevalWith` & `verify2-rs`: positive parity + strict refusal controls."""
        import prove

        def _prove_and_both(stmt_txt, fns=("f",)):
            with tempfile.TemporaryDirectory(prefix="v2_let_") as td:
                sp = os.path.join(td, "t.stmt")
                pp = os.path.join(td, "t.proof")
                with open(sp, "w", encoding="utf-8") as f:
                    f.write(stmt_txt)
                done = []
                for idx, sym in enumerate(fns):
                    later = [f"for {other}" for other in fns[idx + 1 :]]
                    done_lines, _, _ = prove._prove_one_function(
                        sym, "", sp, pp, done, later, prove.EFFORTS, prove.ode.Spec(""), prove.REGISTERS
                    )
                    done = done_lines
                proof_txt = "\n".join(done) + "\n"
            (lrc, lmsg), (rrc, rmsg) = _run_both(stmt_txt, proof_txt)
            self.assertEqual(lrc, 0, f"Lean refused: {lmsg}\nstmt:\n{stmt_txt}\nproof:\n{proof_txt}")
            self.assertEqual(rrc, 0, f"Rust refused: {rmsg}\nstmt:\n{stmt_txt}\nproof:\n{proof_txt}")
            self.assertEqual(lmsg, "shown")
            self.assertTrue(rmsg.startswith("shown"), rmsg)

        def _must_refuse_both(stmt_txt, proof_txt="for f\n"):
            (lrc, lmsg), (rrc, rmsg) = _run_both(stmt_txt, proof_txt)
            self.assertNotEqual(lrc, 0, f"Lean unexpectedly accepted:\n{stmt_txt}")
            self.assertNotEqual(rrc, 0, f"Rust unexpectedly accepted:\n{stmt_txt}")

        # 1. Basic scalar let & multi-use: 2 * (a0 + a1)
        _prove_and_both(
            "fn f\n"
            "i 0 3 .add 64 (.reg .rdi) (.reg .rsi)\n"
            "i 3 6 .add 64 (.reg .rdi) (.reg .rdi)\n"
            "i 6 9 .mov 64 (.reg .rax) (.reg .rdi)\n"
            "i 9 10 .ret\n"
            "arg a0 number\narg a1 number\n"
            "ask (bin < (name a0) (num 1000))\nask (bin < (name a1) (num 1000))\nstack 0\n"
            "returns (let v (bin + (name a0) (name a1)) (bin + (name v) (name v)))\n"
        )

        # 2. Lexical shadowing: `let a0 = a0 + 1; a0` reads outer a0 on RHS, inner a0 in body
        _prove_and_both(
            "fn f\n"
            "i 0 4 .add 64 (.reg .rdi) (.imm 1)\n"
            "i 4 7 .mov 64 (.reg .rax) (.reg .rdi)\n"
            "i 7 8 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 1000))\nstack 0\n"
            "returns (let a0 (bin + (name a0) (num 1)) (name a0))\n"
        )

        # 3. Non-escaping inner scope: `(let a0 = 5; a0) + a0 == 5 + outer a0`
        _prove_and_both(
            "fn f\n"
            "i 0 4 .add 64 (.reg .rdi) (.imm 5)\n"
            "i 4 7 .mov 64 (.reg .rax) (.reg .rdi)\n"
            "i 7 8 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 1000))\nstack 0\n"
            "returns (bin + (let a0 (num 5) (name a0)) (name a0))\n"
        )

        # 4. Shared div/mod via nested let: `(a0 / 8) * 8 + (a0 % 8) == a0`
        _prove_and_both(
            "fn f\n"
            "i 0 3 .mov 64 (.reg .rax) (.reg .rdi)\n"
            "i 3 4 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 1000))\nstack 0\n"
            "returns (let q (bin / (name a0) (num 8)) "
            "(let r (bin % (name a0) (num 8)) "
            "(bin + (bin * (num 8) (name q)) (name r))))\n"
        )

        # 5. Let binding a helper SCall (forces `argumentV` / `as_num_with` proof-stream parity)
        _prove_and_both(
            "def dbl x = (bin + (name x) (name x))\n"
            "fn f\n"
            "i 0 3 .add 64 (.reg .rdi) (.reg .rdi)\n"
            "i 3 7 .add 64 (.reg .rdi) (.imm 1)\n"
            "i 7 10 .mov 64 (.reg .rax) (.reg .rdi)\n"
            "i 10 11 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 1000))\nstack 0\n"
            "returns (let d (call dbl (name a0)) (bin + (name d) (num 1)))\n"
        )

        # 6. Let binding a region and a slice (`SVal.region` & `SVal.slice`)
        _prove_and_both(
            "fn f\n"
            "i 0 4 .movzx8 .rax (.mem .rdi 1)\n"
            "i 4 8 .add 64 (.reg .rax) (.imm 2)\n"
            "i 8 9 .ret\n"
            "arg buf bytes n\narg n number\nask (bin >= (name n) (num 4))\nask (bin < (name n) (num 1000))\nstack 0\n"
            "returns (let r (name buf) (let s (slice (name r) (num 1) (num 3)) "
            "(bin + (index (name s) (num 0)) (call len (name s)))))\n"
        )

        # 7. Let inside an `ifx` condition (`eval_cond_val_mode` parity)
        _prove_and_both(
            "fn f\n"
            "i 0 4 .cmp 64 (.reg .rdi) (.imm 0)\n"
            "i 4 6 .je 12\n"
            "i 6 11 .mov 32 (.reg .rax) (.imm 9)\n"
            "i 11 12 .ret\n"
            "i 12 17 .mov 32 (.reg .rax) (.imm 7)\n"
            "i 17 18 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 10))\nstack 0\n"
            "returns (ifx (let v (bin + (name a0) (num 1)) (bin == (name v) (num 1))) (num 7) (num 9))\n"
        )

        # 8. Let before a tail call with `holdOk = true` (verifies `evalSpec_nonneg` propagation)
        _prove_and_both(
            "def tail_val x = (bin + (name x) (num 3))\n"
            "def wrap x = (let y (bin + (name x) (num 1)) (call tail_val (name y)))\n"
            "fn callee\n"
            "i 0 4 .add 64 (.reg .rdi) (.imm 4)\n"
            "i 4 7 .mov 64 (.reg .rax) (.reg .rdi)\n"
            "i 7 8 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 100))\nstack 0\n"
            "returns (call wrap (name a0))\n"
            "fn caller\n"
            "i 0 5 .call callee\n"
            "i 5 6 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 100))\nstack 16\n"
            "returns (call tail_val (bin + (name a0) (num 1)))\n",
            fns=("callee", "caller"),
        )

        # 9. Strict refusal A: unused out-of-bounds index on RHS (`let bad = buf[100]; 0`)
        _must_refuse_both(
            "fn f\n"
            "i 0 5 .mov 32 (.reg .rax) (.imm 0)\n"
            "i 5 6 .ret\n"
            "arg buf bytes n\narg n number\nask (bin < (name n) (num 10))\nstack 0\n"
            "returns (let bad (index (name buf) (num 100)) (num 0))\n"
        )

        # 10. Strict refusal B: unused underflowing subtraction on RHS (`let bad = a0 - 10; 0`)
        _must_refuse_both(
            "fn f\n"
            "i 0 5 .mov 32 (.reg .rax) (.imm 0)\n"
            "i 5 6 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 20))\nstack 0\n"
            "returns (let bad (bin - (name a0) (num 10)) (num 0))\n"
        )

        # 11. Strict refusal C: boolean binding on RHS (both decidable `0 == 0` and symbolic `a0 == 0`)
        for cmp_expr in ("(bin == (num 0) (num 0))", "(bin == (name a0) (num 0))"):
            _must_refuse_both(
                "fn f\n"
                "i 0 5 .mov 32 (.reg .rax) (.imm 0)\n"
                "i 5 6 .ret\n"
                "arg a0 number\nask (bin < (name a0) (num 20))\nstack 0\n"
                f"returns (let ok {cmp_expr} (num 0))\n"
            )

        # 12. Strict refusal D: list expression as `let` body (`(let x 1 (nil))`)
        _must_refuse_both(
            "fn f\n"
            "i 0 5 .mov 32 (.reg .rax) (.imm 0)\n"
            "i 5 6 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 20))\nstack 0\n"
            "returns (let x (num 1) (nil))\n"
        )

        # 13. Cross-ISA AArch64 check: nested shadowing + non-escaping let verified by BOTH Lean & Rust
        arm_stmt = (
            "fn f\n"
            "machine arm64\n"
            "i 0 4 .addi .x0 .x0 5\n"
            "i 4 8 .ret\n"
            "arg a0 number\nask (bin < (name a0) (num 1000))\nstack 0\n"
            "returns (bin + (let a0 (num 5) (name a0)) (name a0))\n"
        )
        with tempfile.TemporaryDirectory(prefix="v2_let_arm_") as td:
            sp = os.path.join(td, "t.stmt")
            pp = os.path.join(td, "t.proof")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(arm_stmt)
            done_lines, _, _ = prove._prove_one_function(
                "f", "", sp, pp, [], [], prove.EFFORTS, prove.ode.Spec(""), prove.REGISTERS_ARM
            )
            arm_proof = "\n".join(done_lines) + "\n"
        (lrc, lmsg), (rrc, rmsg) = _run_both(arm_stmt, arm_proof)
        self.assertEqual(lrc, 0, lmsg)
        self.assertEqual(rrc, 0, rmsg)
        self.assertEqual(lmsg, "shown")
        self.assertTrue(rmsg.startswith("shown"), rmsg)

    def test_a_constant_shifted_out_of_the_register(self):
        """What is left of a constant is a constant: the proof has nothing to say of it, and both verifiers know the number."""
        for number, bits in ((404563847111, 45), (3, 63), (1, 63), (2**32 - 1, 40)):
            left = number * 2**bits % 2**64
            for says in (left, left ^ 2**63):
                stmt = (f"fn f\ni 0 10 .mov 64 (.reg .rax) (.imm {number})\ni 10 14 .shl64 .rax {bits}\ni 14 15 .ret\n"
                        f"returns (num {says})\nstack 0\n")
                (rc_l, out_l), (rc_v, out_v) = _run_both(stmt, "for f\n")
                self.assertEqual((rc_l == 0, rc_v == 0), (says == left,) * 2, (number, bits, out_l[-300:], out_v[-300:]))

    def test_a_register_is_no_number(self):
        for operand, good in (("0x40", True), (".x3", False)):
            for first in (".nop", ".b 8"):                                                       # (also where no path comes to it)
                stmt = f"fn f\nmachine arm64\ni 0 4 {first}\ni 4 8 .prfm_l1 .x0 {operand}\ni 8 12 .ret\narg a number\nstack 0\n"
                (rc_l, out_l), (rc_v, out_v) = _run_both(stmt, "for f\n")
                self.assertEqual((rc_l == 0, rc_v == 0), (good,) * 2, (operand, first, out_l, out_v))

    def test_what_lies_below_the_stack_pointer_uncovers_nothing(self):
        """Eight bytes written over a part of an older number are forgotten where the stack pointer passes them, and the older number does not come back."""
        for value, holds in ((0x500000007, 5), (7, 0)):
            for says in (holds, 1):
                stmt = ("fn f\ni 0 4 .sub 64 (.reg .rsp) (.imm 24)\ni 4 14 .mov 64 (.reg .rax) (.imm 1)\ni 14 19 .mov 64 (.mem .rsp 16) (.reg .rax)\n"
                        f"i 19 29 .mov 64 (.reg .rax) (.imm {value})\ni 29 34 .mov 64 (.mem .rsp 12) (.reg .rax)\n"
                        "i 34 38 .add 64 (.reg .rsp) (.imm 16)\ni 38 42 .mov 64 (.reg .rax) (.mem .rsp 0)\ni 42 46 .add 64 (.reg .rsp) (.imm 8)\ni 46 47 .ret\n"
                        f"returns (num {says})\nstack 24\n")
                (rc_l, out_l), (rc_v, out_v) = _run_both(stmt, "for f\n")
                self.assertEqual((rc_l == 0, rc_v == 0), (says == holds,) * 2, (value, says, out_l[-300:], out_v[-300:]))

    def test_an_array_given_only_to_write_is_not_read(self):
        for kind, at, good in (("inout", 0, True), ("inout", 8, False), ("out", 0, False), ("out", 8, False)):
            stmt = ("fn f\ni 0 10 .mov 64 (.reg .rcx) (.imm 5)\ni 10 13 .mov 64 (.mem .rdi 0) (.reg .rcx)\n"
                    f"i 13 17 .mov 64 (.reg .rax) (.mem .rdi {at})\ni 17 18 .ret\narg o {kind} 16\nreturns (num 5)\nstack 0\n")
            (rc_l, out_l), (rc_v, out_v) = _run_both(stmt, "for f\n")
            self.assertEqual((rc_l == 0, rc_v == 0), (good,) * 2, (kind, at, out_l[-300:], out_v[-300:]))
            for said in (out_l, out_v): self.assertEqual("a read of a run given only to write" in said, kind == "out", said)

    def test_no_bytes_of_the_frame_are_no_array(self):
        """A part of the frame that is handed on has at least one byte."""
        for size, good in ((8, True), (0, False)):
            stmt = (f"fn none\ni 0 7 .mov 64 (.reg .rax) (.imm 3)\ni 7 8 .ret\narg p bytes {size}\nreturns (num 3)\nstack 0\n"
                    "fn f\ni 0 4 .sub 64 (.reg .rsp) (.imm 24)\ni 4 14 .mov 64 (.reg .rax) (.imm 1)\ni 14 19 .mov 64 (.mem .rsp 0) (.reg .rax)\n"
                    "i 19 22 .mov 64 (.reg .rdi) (.reg .rsp)\ni 22 27 .call none\ni 27 31 .add 64 (.reg .rsp) (.imm 24)\ni 31 32 .ret\nreturns (num 3)\nstack 40\n")
            (rc_l, out_l), (rc_v, out_v) = _run_both(stmt, "for none\nfor f\n")
            self.assertEqual(rc_l == 0, rc_v == 0, (size, out_l, out_v))
            self.assertFalse(rc_l == 0 and not good, (size, out_l))

    def test_the_first_of_two_instructions_without_a_row_is_named(self):
        """Of two instructions that no row of the table is, the Rust verifier names the first, each time it is asked (it once named either,
        as the order of a hash table fell)."""
        for stmt in ("fn f\ni 0 4 .mov 64 (.reg .rax) (.reg .rbq)\ni 4 8 .mov 64 (.reg .rbq) (.reg .rax)\ni 8 9 .ret\nstack 0\n",
                     "fn f\nmachine arm64\ni 0 4 .mov .x0 .x99\ni 4 8 .mov .x99 .x0\ni 8 12 .ret\nstack 0\n"):
            first = stmt.split("\n")[1 + stmt.startswith("fn f\nmachine")].split(" ", 3)[3]
            with self.subTest(first=first):
                said = {_run_both(stmt, "for f\n")[1] for _ in range(8)}
                self.assertEqual(len(said), 1, said)
                rc, out = said.pop()
                self.assertEqual(rc, 1, out)
                self.assertIn(f"no table row matches `{first}`", out)

    def test_one_change_that_a_rule_refuses(self):
        """Statements that both verifiers show, each with one change that one rule refuses: a vector register that holds other words on one
        of the two paths where they meet, vectors stored one byte past the end of the run given to write, sixteen bytes of a run that is not
        whole words, a stack slot that a join or a check names after its last byte was written over."""
        vec = ("fn f\ni 0 4 needs=avx .xloadu 1 .rsi 0x0\ni 4 8 needs=avx .xloadu 2 .rdx 0x0\ni 8 12 needs=avx .xmov 3 1\ni 12 16 .cmp 64 (.reg .rcx) (.imm 0x0)\n"
               "i 16 18 .jne 0x18\ni 18 22 needs=avx .xpaddd 3 1 2\ni 22 24 .jmp 0x1C\ni 24 28 needs=avx .xpaddd 3 1 2\ni 28 32 needs=avx .xstoreu .rdi 0x0 3\n"
               "i 32 33 .ret\narg a0 out 16\narg a1 bytes 16\narg a2 bytes 16\narg a3 number\nneeds avx\nalign a1 4\nalign a2 4\ndisjoint a0 a1 1\ndisjoint a0 a2 1\n"
               "ensures a0 (num 0) (num 16) (call le_bytes (num 4) (each (bin +32 (call .u32 (name a1) (bin * (num 4) (name v0))) (call .u32 (name a2) (bin * (num 4) (name v0)))) v0 (num 0) (num 4)))\n"
               "stack 0\n")
        joined = ("for f\njoin 28\nfact (bin == (name a3) (name a3))\nkeep rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15\nkeep_vec xmm1 xmm2 xmm3\n"
                  "t live\nt live\nt dead\nd 0 1:1\nd -1 1:-1\nq 0 1\nt words\n")
        cases = {
            "a vector register that holds other words on one path": (vec, joined, "i 24 28 needs=avx .xpaddd 3 1 2", "i 24 28 needs=avx .xpaddd 6 1 2"),
            "a pair of vectors stored past the end of a run": ("fn f\nmachine arm64\ni 0 4 .ldr128 4 .x0 0\ni 4 8 .ldr128 2 .x0 16\ni 8 12 .stnp128 4 2 .x1 224\n"
                                                               "i 12 16 .ret\narg a0 bytes 32\narg a1 out 256\nstack 0\n", "for f\n", "arg a1 out 256", "arg a1 out 255"),
            "a vector stored past the end of a run": ("fn f\ni 0 4 .xloadu 0 .rsi 0x0\ni 4 8 .xstoreu .rdi 0xF0 0\ni 8 9 .ret\narg a0 out 256\narg a1 bytes 16\nstack 0\n",
                                                      "for f\n", "arg a0 out 256", "arg a0 out 255"),
            "sixteen bytes of a run that is not whole words": ("fn f\nmachine arm64\ni 0 4 .ldr128 2 .x1 16\ni 4 8 .str128 2 .x1 0\ni 8 12 .ret\narg a0 bytes 16\n"
                                                               "arg a1 inout 256\nstack 0\n", "for f\n", "arg a1 inout 256", "arg a1 inout 255"),
            "sixteen bytes of a run that is not whole words, on x86-64": ("fn f\ni 0 4 .xloadu 2 .rsi 0x10\ni 4 8 .xstoreu .rsi 0x0 2\ni 8 9 .ret\narg a0 bytes 16\n"
                                                                          "arg a1 inout 256\nstack 0\n", "for f\n", "arg a1 inout 256", "arg a1 inout 255"),
            "a stack slot that a join names, its last byte written over": (
                "fn f\n" + "".join(f"i {4 * k} {4 * k + 4} {row}\n" for k, row in enumerate((
                    ".sub 64 (.reg .rsp) (.imm 8)", ".mov 64 (.mem .rsp 0) (.reg .rdi)", ".mov 64 (.reg .r10) (.reg .rsi)", ".cmp 64 (.reg .rsi) (.imm 1)", ".jb 24",
                    ".mov 64 (.reg .r11) (.reg .rsi)", ".mov 64 (.reg .rax) (.mem .rsp 0)", ".add 64 (.reg .rsp) (.imm 8)", ".ret"))) +
                "arg n number\narg m number\nreturns (name n)\nstack 16\n",
                "for f\njoin 24\nslot c -8\nfact (bin == (name c) (name n))\nkeep rsp rbx rbp r12 r13 r14 r15\nt live\nt live\n",
                ".mov 64 (.reg .r10) (.reg .rsi)", ".mov 8 (.mem .rsp 7) (.reg .rsi)"),
            "a stack slot that a check names, its last byte written over": (
                "fn f\n" + "".join(f"i {4 * k} {4 * k + 4} {row}\n" for k, row in enumerate((
                    ".sub 64 (.reg .rsp) (.imm 8)", ".mov 64 (.mem .rsp 0) (.reg .rdi)", ".mov 64 (.reg .r10) (.reg .rsi)", ".mov 64 (.reg .rax) (.reg .rdi)",
                    ".add 64 (.reg .rsp) (.imm 8)", ".ret"))) + "arg n number\narg m number\nreturns (name n)\nstack 16\n",
                "for f\ncheck 12\nslot c -8\nfact (bin == (name c) (name n))\n", ".mov 64 (.reg .r10) (.reg .rsi)", ".mov 8 (.mem .rsp 7) (.reg .rsi)"),
        }
        for name, (stmt, proof, old, new) in cases.items():
            self.assertEqual(stmt.count(old), 1, name)
            for text, shown in ((stmt, True), (stmt.replace(old, new), False)):
                with self.subTest(name, shown=shown):
                    (rc_l, out_l), (rc_v, out_v) = _run_both(text, proof)
                    self.assertEqual((rc_l == 0, rc_v == 0), (shown, shown), (out_l, out_v))

    def test_what_is_handed_to_a_called_function(self):
        """The bytes that a called function may read or write lie in what this function was given, or in its frame; and what its contract asks of
        them is known. Each case: the called function, what this one does before the call, its contract, and a number that is right and one that is not."""
        copy = ("fn g\ni 0 4 .xloadu 0 .rsi 0\ni 4 8 .xstoreu .rdi 0 0\ni 8 9 .ret\narg o out 16\narg a bytes 16\nhidden a\n"
                "ensures o (num 0) (num 16) (name a)\nstack 0\n")
        zeros = "fn g\ni 0 3 .mov 64 (.reg .rax) (.imm 0)\ni 3 5 .mov 64 (.mem .rdi 0) (.reg .rax)\ni 5 6 .ret\narg o out {0}\nensures o (num 0) (num {0}) (call zeros{0})\nstack 0\n"
        listed = ("fn g\ni 0 3 .mov 64 (.reg .rax) (.imm 0)\ni 3 5 .mov 32 (.mem .rdi 0) (.reg .rax)\ni 5 6 .ret\narg o out 4\n"
                  "ensures o (num 0) (num 4) (list (num 0) (num 0) (num 0) (num 0))\nstack 0\n")
        below = "fn g\ni 0 4 .mov 64 (.reg .rax) (.mem .rdi 8)\ni 4 5 .ret\narg a bytes 16\nask (bin < (call .u64 (name a) (num 8)) (num 100))\nstack 0\n"
        slices = ("fn g\ni 0 4 .xloadu 0 .rsi 0\ni 4 8 .xstoreu .rdi 0 0\ni 8 9 .ret\narg o out 16\narg a bytes n\narg n number\nask (bin >= (name n) (num 16))\n"
                  "ensures o (num 0) (num 16) (call firsts (name a))\nstack 0\n")
        both = slices.replace("bytes n\narg n number\nask (bin >= (name n) (num 16))\n", "bytes 16\nask (bin < (call .u64 (name a) (num 8)) (num 100))\n")
        frame = [".sub 64 (.reg .rsp) (.imm {n})", ".mov 64 (.reg .rdi) (.reg .rsp)"]
        moved = [".add 64 (.reg .rdi) (.imm {n})"]
        overlap = ([".sub 64 (.reg .rsp) (.imm 32)", ".mov 64 (.reg .rax) (.imm 1)"] + [f".mov 64 (.mem .rsp {o}) (.reg .rax)" for o in (0, 8, 16, 24)]
                   + [".mov 64 (.reg .rdi) (.reg .rsp)", ".mov 64 (.reg .rsi) (.reg .rsp)", ".add 64 (.reg .rsi) (.imm {n})"])
        filled = [".sub 64 (.reg .rsp) (.imm 16)", ".mov 64 (.reg .rax) (.imm {n})", ".mov 64 (.mem .rsp 0) (.reg .rax)", ".mov 64 (.mem .rsp 8) (.reg .rax)", ".mov 64 (.reg .rsi) (.reg .rsp)"]
        cases = {
            "words to read of a slice of so many bytes": (copy, [], "arg o out 16\narg p bytes n\narg n number\nask (bin >= (name n) (num {n}))\n", 16, 15),
            "words to read, further on": (copy, [".add 64 (.reg .rsi) (.imm {n})"], "arg o out 16\narg a bytes 20\n", 4, 8),
            "words to write, further on": (copy, moved, "arg o out 20\narg a bytes 16\n", 4, 8),
            "words to write, not at a word": (copy, moved, "arg o out 24\narg a bytes 16\n", 2, 10),
            "words to write in the frame": (copy, frame, "arg o out 16\narg a bytes 16\n", 16, 8),
            "bytes to write, further on": (zeros.format(8), moved, "arg o out 12\n", 4, 8),
            "bytes to write in the frame": (zeros.format(8), frame, "arg o out 16\n", 8, 0),
            "a list of bytes, further on": (listed, moved, "arg o out 8\n", 4, 5),
            "a slice, further on": (slices, [".add 64 (.reg .rsi) (.imm {n})"], "arg o out 16\narg a bytes n\narg n number\nask (bin >= (name n) (num 24))\n", 0, 8),
            "a number below a bound": (below, [], "arg a bytes 16\nask (bin < (call .u64 (name a) (num 8)) (num {n}))\n", 100, 101),
            "a number of so many bytes below a bound": (below, [], "arg a bytes 16\nask (bin < (call .u{n} (name a) (num 8)) (num 100))\n", 64, 32),
            "a number below a bound, further on": (below, [".add 64 (.reg .rdi) (.imm {n})"], "arg a bytes 24\nask (bin < (call .u64 (name a) (num 16)) (num 100))\n", 8, 0),
            "a number in the frame below a bound": (both, filled, "arg o out 16\n", 99, 100),
            "words to read where the called function writes": (copy, overlap, "", 16, 8),
        }
        defs = "def firsts a = (slice (name a) (num 0) (num 16))\n" + "".join(f"def zeros{n} = (each (num 0) i (num 0) (num {n}))\n" for n in (6, 8))
        import prove
        def prove_pair(stmt_txt):
            with tempfile.TemporaryDirectory() as td:
                sp, pp = os.path.join(td, "s.stmt"), os.path.join(td, "s.pf")
                with open(sp, "w") as f_s: f_s.write(stmt_txt)
                done = []
                for idx, sym in enumerate(("g", "f")):
                    later = [f"for {o}" for o in ("g", "f")[idx + 1:]]
                    done, _, _ = prove._prove_one_function(sym, "", sp, pp, done, later, prove.EFFORTS, prove.ode.Spec(""), prove.REGISTERS)
                return "\n".join(done) + "\n"

        for name, (called, before, given, *numbers) in cases.items():
            good_proof = None
            for n, good in zip(numbers, (True, False)):
                with self.subTest(name, n=n):
                    grown = next((l.replace(".sub", ".add").format(n=n) for l in before if l.startswith(".sub 64 (.reg .rsp)")), None)
                    code = [l.format(n=n) for l in before] + [".call g"] + [grown] * (grown is not None) + [".ret"]
                    stmt = called + "fn f\n" + "".join(f"i {4 * k} {4 * k + 4} {row}\n" for k, row in enumerate(code)) + given.format(n=n) + "stack 40\n" + defs
                    if good:
                        good_proof = prove_pair(stmt)
                        proof = good_proof
                    else:
                        with self.assertRaises(SystemExit):
                            prove_pair(stmt)
                        proof = good_proof
                    (rc_l, out_l), (rc_v, out_v) = _run_both(stmt, proof)
                    self.assertEqual((rc_l == 0, rc_v == 0), (good, good), (out_l, out_v))
                    if not good: self.assertIn("in f", out_l)

    def test_words_handed_to_a_function_that_may_show_them(self):
        """A called function whose contract lets the words it is given to read show in its trace is given words of the frame: words that
        are numbers are shown by both, words of what this function keeps out of the trace are refused by both."""
        called = ("fn g\ni 0 4 .xloadu 0 .rsi 0\ni 4 8 .xstoreu .rdi 0 0\ni 8 9 .ret\narg o out 16\narg a bytes 16\n"
                  "ensures o (num 0) (num 16) (name a)\nstack 0\n")
        numbers = [".mov 64 (.reg .rax) (.imm 1)", ".mov 64 (.mem .rsp 16) (.reg .rax)", ".mov 64 (.mem .rsp 24) (.reg .rax)"]
        kept_out = [".mov 64 (.reg .rax) (.mem .rdi 0)", ".mov 64 (.mem .rsp 16) (.reg .rax)", ".mov 64 (.reg .rax) (.mem .rdi 8)", ".mov 64 (.mem .rsp 24) (.reg .rax)"]
        for fill, good in ((numbers, True), (kept_out, False)):
            code = [".sub 64 (.reg .rsp) (.imm 40)", *fill, ".mov 64 (.reg .rdi) (.reg .rsp)", ".mov 64 (.reg .rsi) (.reg .rsp)", ".add 64 (.reg .rsi) (.imm 16)",
                    ".call g", ".add 64 (.reg .rsp) (.imm 40)", ".ret"]
            stmt = (called + "fn f\n" + "".join(f"i {4 * k} {4 * k + 4} {row}\n" for k, row in enumerate(code))
                    + "arg b bytes 16\nhidden b\nstack 56\n")
            with self.subTest(good=good):
                (rc_l, out_l), (rc_v, out_v) = _run_both(stmt, "for g\nt words\nfor f\nt value\n")
                self.assertEqual((rc_l == 0, rc_v == 0), (good, good), (out_l, out_v))

    def test_what_a_place_may_not_say(self):
        """What a loop or a join leaves out of what was known before it, and what it may not keep. Each case: the statement, its proof, and the reason
        for which both verifiers refuse it, or None where it is right."""
        def rows(*code): return "".join(f"i {4 * k} {4 * k + 4} {row}\n" for k, row in enumerate(code))
        def of_loop(*body, head=".mov 64 (.reg .rax) (.imm 0)"): return rows(head, ".cmp 64 (.reg .rdi) (.imm 1)", f".jb {4 * len(body) + 20}", *body, ".sub 64 (.reg .rdi) (.imm 1)", ".jmp 4", ".ret")
        def low_byte(at): return rows(".mov 64 (.reg .rax) (.reg .rsi)", ".mov 8 (.reg .rax) (.imm 0)", ".movzx8 .rcx (.reg .rax)", ".cmp 64 (.reg .rcx) (.imm 0)", ".jne 40",
                                      ".cmp 64 (.reg .rdi) (.imm 1)", ".jb 40", ".mov 64 (.reg .rax) (.reg .rsi)", ".sub 64 (.reg .rdi) (.imm 1)", f".jmp {at}", ".ret")
        def of_join(row): return rows(".cmp 64 (.reg .rdi) (.imm 1)", ".jb 16", ".mov 64 (.reg .rax) (.imm 5)", ".jmp 20", row, ".ret")
        keep, both = "keep rsp rsi rdx rbx rbp r12 r13 r14 r15\n", "t live\nt live\n"
        def place(more="", at=4, also="", keep=keep): return f"for f\nplace {at}\nname k rdi\n{keep}{also}decreases (name k)\n{more or both}"
        either = place("t left\n" + both + "t left\n", also="fact (bin || (bin == (name h) (name h)) (bin == (name h) (num 1)))\n")
        two = "arg n number\narg h number\n"
        for name, stmt, proof, why in (
                ("a vector register that is free", of_loop(".xloadu 2 .rsi 0") + "arg n number\narg a bytes 16\nkeepsvec xmm1\n", place(), None),
                ("a vector register that is to be kept", of_loop(".xloadu 1 .rsi 0") + "arg n number\narg a bytes 16\nkeepsvec xmm1\n", place(), "callee-saved vector register"),
                ("the low byte of a register, set in the loop", low_byte(4) + two + "hidden h\n", place(also="marked rax\n"), None),
                ("the low byte of a register, set before the loop", low_byte(8) + two + "hidden h\n", place(at=8, also="marked rax\n"), "on a flag that may depend"),
                ("an either-or of a number that may show", of_loop() + two, either, None),
                ("an either-or of a number that may not show", of_loop() + two + "hidden h\n", either, None),
                ("a place that does not keep the stack pointer", of_loop() + "arg n number\n", place(keep="keep rbx rbp r12 r13 r14 r15\n"), "the stack pointer"),
                ("a join of two paths with one value", of_join(".mov 64 (.reg .rax) (.imm 5)") + two, f"for f\njoin 20\n{keep[:-1]} rax\n{both}", None),
                ("a join that keeps what one path has made", of_join(".and 64 (.reg .rax) (.reg .rsi)") + two, f"for f\njoin 20\n{keep[:-1]} rax\n{both}", "scope")):
            with self.subTest(name):
                for rc, out in _run_both(f"fn f\n{stmt}stack 0\n", proof):
                    self.assertEqual(rc == 0, why is None, out)
                    if why: self.assertIn(why, out)

    def test_words_and_lists_end_where_the_array_ends(self):
        for at, good in ((16, True), (20, False)):
            stmt = f"fn f\ni 0 4 .xloadu 0 .rdi {at}\ni 4 8 .xstoreu .rsi 0 0\ni 8 9 .ret\narg io inout 32\narg o out 16\nstack 0\n"
            for rc, out in _run_both(stmt, "for f\n"): self.assertEqual(rc == 0, good, out)
        listed = ("fn g\ni 0 3 .mov 64 (.reg .rax) (.imm 0)\ni 3 5 .mov 32 (.mem .rdi 0) (.reg .rax)\ni 5 6 .ret\narg o out 4\n"
                  "ensures o (num 0) (num 4) (list (num 0) (num 0) (num 0) (num 0))\nstack 0\n")
        for kind in ("out", "inout"):
            for size, good in ((4, True), (3, False)):
                stmt = listed + f"fn f\ni 0 5 .jmp g\narg o {kind} {size}\nensures o (num 0) (num {size}) (call zeros)\nstack 0\ndef zeros = (each (num 0) i (num 0) (num {size}))\n"
                for rc, out in _run_both(stmt, "for g\nt value\nfor f\nt value\nt value\n"): self.assertEqual(rc == 0, good, out)


if __name__ == "__main__":
    unittest.main()
