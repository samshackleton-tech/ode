#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 9 (`examples/verifier/verifier_stage9.ode`).

Verifies the 59-function end-to-end raw AArch64 machine-code verifier in 100% portable
High-Level Ode (composing `verifier_arm64_decode_spec.ode`, `verifier_arm64_decode_reference.ode`,
`verifier_stage8.ode`, and `verifier_stage6.ode` strictly by content-addressed BLAKE3-256 digests):
  1. Packs and dual-verifies (`odeverify` + `ode-verify2`) on BOTH x86-64 and AArch64 with an
     identical nameless contract ID across architectures and 100% executable coverage.
  2. Executes Stage 9 natively on the host CPU (x86-64 Linux ELF or Apple Silicon AArch64 JIT):
       - 4 real Ode programs compiled to real AArch64 `.text` machine code (zero external decoder
         in the verification loop);
       - 4 self-verification partitions covering the entire domain `0 <= r <= 31` of `reg_of`,
         sliced directly out of Stage 9's own compiled AArch64 `.text` section;
       - 10 adversarial raw-machine-code, header, witness-record, and certificate attacks (all 10
         must be refused with return value 0).
"""
import concurrent.futures
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from math import gcd as _gcd

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LANG = os.path.join(ROOT, "lang")
KCHECK = os.path.join(ROOT, "kcheck")
TASKS = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
VER = os.path.join(HERE, "examples", "verifier")
STD_DIR = os.path.join(ROOT, "std")

for p in (HERE, LANG, KCHECK):
    if p not in sys.path:
        sys.path.insert(0, p)

import klin
import ode_audit
import ode_tool
import ode_unified
import prove

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARM_MACHINE = platform.machine() in ("arm64", "aarch64")
IS_MAC_ARM = platform.system() == "Darwin" and ARM_MACHINE

MASK64 = (1 << 64) - 1
DEAD = 0xFFFFFFFF
ARM64_RET = 0xD65F03C0
EXPECTED_STAGE9_CONTRACT = "asfv55lx3e4vzjamsetegbwz3vwzanyjkjloqcg3wfngtsfonyda"


def _enc_row95(vec):
    out = bytearray(512)
    for k, v in enumerate(vec[:32]):
        sg = 1 if v < 0 else 0
        mag = -v if v < 0 else v
        assert mag < (1 << 95), f"Cell95 overflow: {v}"
        struct.pack_into("<QII", out, k * 16, mag & MASK64, mag >> 64, sg)
    return bytes(out)


def _r_const(c):
    r = [0] * 32
    r[0] = c
    return r


def _r_var(i):
    r = [0] * 32
    r[i] = 1
    return r


def _r_add(a, b):
    return [a[i] + b[i] for i in range(32)]


def _r_sub(a, b):
    return [a[i] - b[i] for i in range(32)]


def _r_neg(a):
    return [-x for x in a]


def _to_klin(vec):
    c = tuple(sorted((f"v{i - 1:05d}", v) for i, v in enumerate(vec) if i > 0 and v != 0))
    return klin.Lin(c, vec[0])


def _build_farkas_cert(facts, goal_row):
    """Build a Stage-8/Stage-6 certificate refuting `facts + [goal_row]`."""
    if goal_row[0] < 0 and all(x == 0 for x in goal_row[1:32]):
        buf = bytearray()
        buf += struct.pack("<IIII", 1, 0, 0, 0)
        buf += bytes(16)
        buf += _enc_row95(goal_row)
        return bytes(buf)
    sys_raw = [list(f[:32]) for f in facts] + [list(goal_row[:32])]
    sys_lin = [klin.Facts.norm(_to_klin(v)) for v in sys_raw]
    pf = prove.refutation(sys_lin, seed=-1)
    assert pf is not None, f"prove.refutation failed for goal={goal_row[:6]} under {len(facts)} facts"
    lines = prove.proof_text(pf, sys_lin, raw_given=[str(i) for i in range(len(sys_lin))])
    if lines[0].startswith("p "):
        p_idxs = [int(x) for x in lines[0].split()[1:]]
        step_lines = lines[1:]
    else:
        p_idxs = [int(ln.split()[1]) for ln in lines if ln.startswith("r ")]
        step_lines = [ln for ln in lines if not ln.startswith("r ")]
    assert p_idxs, f"unexpected proof_text: {lines}"
    raw_steps = []
    for ln in step_lines:
        toks = ln.split()
        if toks[0] == "s":
            raw_steps.append((int(toks[1]), int(toks[2]), int(toks[3]), int(toks[4]), int(toks[5])))
    goal_sys_idx = len(facts)
    if goal_sys_idx not in p_idxs:
        p_idxs.append(goal_sys_idx)
    pos_goal = p_idxs.index(goal_sys_idx)
    perm = {}
    new_p = []
    for old_i, si_idx in enumerate(p_idxs):
        if old_i == pos_goal:
            continue
        perm[old_i] = len(new_p)
        new_p.append(si_idx)
    perm[pos_goal] = len(new_p)
    new_p.append(goal_sys_idx)
    n_init = len(new_p)
    n_init_old = len(p_idxs)
    all_rows = [list(sys_raw[si_idx]) for si_idx in new_p]
    used_hints = [si_idx for si_idx in new_p[:-1]] + [0]
    steps = []
    norm_idx = {}
    for i in range(n_init):
        rv = all_rows[i]
        g = 0
        for k in range(1, 32):
            g = _gcd(g, abs(rv[k]))
        if g > 1:
            norm_idx[i] = len(all_rows)
            nr = [rv[0] // g] + [rv[k] // g for k in range(1, 32)]
            all_rows.append(nr)
            steps.append((i, 1, i, 1, 2 * g))
        else:
            norm_idx[i] = i
    step_base = len(all_rows)
    for ia, wa, ib, wb, dv in raw_steps:
        ni_a = norm_idx[perm[ia]] if ia < n_init_old else (step_base + (ia - n_init_old))
        ni_b = norm_idx[perm[ib]] if ib < n_init_old else (step_base + (ib - n_init_old))
        ra, rb = all_rows[ni_a], all_rows[ni_b]
        comb = [wa * ra[k] + wb * rb[k] for k in range(32)]
        if dv > 1:
            comb[0] = comb[0] // dv
            for k in range(1, 32):
                assert comb[k] % dv == 0
                comb[k] = comb[k] // dv
        all_rows.append(comb)
        steps.append((ni_a, wa, ni_b, wb, dv))
    assert all_rows[-1][0] < 0 and all(x == 0 for x in all_rows[-1][1:])
    pad_hints = ((n_init * 4 + 15) // 16) * 16
    buf = bytearray()
    buf += struct.pack("<IIII", n_init, len(steps), 0, 0)
    hb = bytearray(pad_hints)
    for i, h in enumerate(used_hints):
        struct.pack_into("<I", hb, i * 4, h)
    buf += hb
    for r in all_rows:
        buf += _enc_row95(r)
    for (ia, wa, ib, wb, dv) in steps:
        buf += struct.pack("<IIQQQ", ia, ib, wa, wb, dv)
    return bytes(buf)


def _decode_arm64_word_py(w, i):
    """Reference Python mirror of `verifier_arm64_decode_spec.ode` for building Alice's witness."""
    def reg(r):
        if r <= 3:
            return r
        if r < 8:
            return 8
        if r <= 11:
            return r - 4
        return 8

    def cond(c):
        return {3: 0, 2: 1, 9: 2, 8: 3, 0: 4}.get(c, 5)

    if w == ARM64_RET:
        form = 12
    elif (w >> 26) == 5:
        form = 11
    elif (w >> 24) == 84 and ((w >> 4) & 1) == 0:
        form = 10
    elif (w >> 21) == 1684:
        form = 1
    elif (w >> 21) == 1360 and ((w >> 5) & 2047) == 31:
        form = 2
    elif (w >> 21) == 1112 and ((w >> 10) & 63) == 0:
        form = 3
    elif (w >> 22) == 580:
        form = 4
    elif (w >> 21) == 1624 and ((w >> 10) & 63) == 0:
        form = 5
    elif (w >> 22) == 836:
        form = 6
    elif (w >> 21) == 1880 and ((w >> 10) & 63) == 0 and (w & 31) == 31:
        form = 8
    elif (w >> 22) == 964 and (w & 31) == 31:
        form = 9
    else:
        form = 0

    def tgt(off, half):
        if off < half:
            return i + off if i + off <= 63 else 64
        return (i + off - 2 * half) if 2 * half <= i + off else 64

    d, n, m = w & 31, (w >> 5) & 31, (w >> 16) & 31
    jt = tgt((w >> 5) & 524287, 262144)
    bt = tgt(w & 67108863, 33554432)
    ok = (
        (form == 12)
        or (form == 11 and bt < 64)
        or (form == 10 and (cond(w & 15) < 5 or (w & 15) == 1) and jt < 64)
        or (form == 1 and reg(d) < 8)
        or (form == 2 and reg(d) < 8 and reg(m) < 8)
        or (form in (3, 5) and reg(d) < 8 and reg(n) < 8 and reg(m) < 8 and (d != m or d == n))
        or (form in (4, 6) and reg(d) < 8 and reg(n) < 8)
        or (form == 8 and reg(n) < 8 and reg(m) < 8)
        or (form == 9 and reg(n) < 8)
    )
    if not ok:
        return (0, 0, 0, 0), (0, 0, 0, 0)
    a_dst = reg(d) if 3 <= form <= 6 else 0
    a_src = reg(n) if 3 <= form <= 6 else 0
    b_dst = reg(d) if form <= 6 else (reg(n) if form <= 9 else (5 if (form == 10 and (w & 15) == 1) else (cond(w & 15) if form == 10 else 0)))
    b_src = reg(m) if form in (2, 3, 5, 8) else 0
    if form == 1:
        b_imm = (w >> 5) & 65535
    elif form in (4, 6, 9):
        b_imm = (w >> 10) & 4095
    elif form == 10:
        b_imm = 2 * jt
    elif form == 11:
        b_imm = 2 * bt
    else:
        b_imm = 0
    return (2, a_dst, a_src, 0), (form, b_dst, b_src, b_imm)


def build_stage9_bundle(raw_words, n_args, pre_facts, want_row):
    """Build a complete Stage-9 `(prog, states, certs)` bundle directly from raw AArch64 `.text` words."""
    assert 1 <= len(raw_words) <= 64
    words64 = list(raw_words) + [ARM64_RET] * (64 - len(raw_words))
    insns = []
    for i, w in enumerate(words64):
        ra, rb = _decode_arm64_word_py(w, i)
        assert ra[0] == 2, f"unsupported AArch64 word 0x{w:08x} at slot {i}"
        insns.append(ra)
        insns.append(rb)
    assert len(insns) == 128

    row_pool = []
    certs_buf = bytearray(16)

    def alloc_rows(rlist):
        idx = len(row_pool)
        row_pool.extend(rlist)
        return idx

    def add_cert(facts, goal_row):
        off = len(certs_buf)
        certs_buf.extend(_build_farkas_cert(facts, goal_row))
        return off

    def jcc_guard(cond, side, fa, fb):
        if cond == 0:
            return (_r_sub(fb, fa) if side == 0 else _r_sub(fa, fb)), (1 if side == 0 else 0)
        if cond == 1:
            return (_r_sub(fa, fb) if side == 0 else _r_sub(fb, fa)), (0 if side == 0 else 1)
        if cond == 2:
            return (_r_sub(fb, fa) if side == 0 else _r_sub(fa, fb)), (0 if side == 0 else 1)
        if cond == 3:
            return (_r_sub(fa, fb) if side == 0 else _r_sub(fb, fa)), (1 if side == 0 else 0)
        return None, 0

    def can_refute(facts, goal_row):
        if goal_row[0] < 0 and all(x == 0 for x in goal_row[1:32]):
            return True
        sys_lin = [klin.Facts.norm(_to_klin(f)) for f in facts] + [klin.Facts.norm(_to_klin(goal_row))]
        return prove.refutation(sys_lin, seed=-1) is not None

    alloc_rows([_r_const(0)])
    init_regs = [_r_var(i + 1) if i < n_args else _r_const(0) for i in range(8)]
    init_reg_row = alloc_rows(init_regs)
    init_fact_row = alloc_rows(pre_facts)
    state_recs = []
    work = [{
        "pc": 0, "regs": init_regs, "reg_row": init_reg_row,
        "facts": list(pre_facts), "fact_row": init_fact_row,
        "flags": None, "flag_row": 0, "flag_valid": 0,
    }]
    si = 0
    while si < len(work):
        st = work[si]
        op, dst, src, imm = insns[st["pc"]]
        hdr = {
            "pc": st["pc"], "n_facts": len(st["facts"]), "reg_row": st["reg_row"],
            "flag_row": st["flag_row"], "fact_row": st["fact_row"],
            "flag_valid": st["flag_valid"],
            "succ0": 0, "succ1": 0, "cert0": 0, "cert1": 0,
        }
        if op in (1, 2, 3, 4, 5, 6):
            nregs = [list(r) for r in st["regs"]]
            if op == 1:
                nregs[dst] = _r_const(imm)
            elif op == 2:
                nregs[dst] = list(st["regs"][src])
            elif op == 3:
                nregs[dst] = _r_add(st["regs"][dst], st["regs"][src])
            elif op == 4:
                nregs[dst] = _r_add(st["regs"][dst], _r_const(imm))
            elif op == 5:
                nregs[dst] = _r_sub(st["regs"][dst], st["regs"][src])
            else:
                nregs[dst] = _r_sub(st["regs"][dst], _r_const(imm))
            if op in (3, 4, 5, 6):
                lo_g = _r_neg(nregs[dst]); lo_g[0] -= 1
                hi_g = list(nregs[dst]); hi_g[0] -= (1 << 64)
                hdr["cert0"] = add_cert(st["facts"], lo_g)
                hdr["cert1"] = add_cert(st["facts"], hi_g)
            s_rrow = alloc_rows(nregs)
            hdr["succ0"] = len(work)
            work.append({
                "pc": st["pc"] + 1, "regs": nregs, "reg_row": s_rrow,
                "facts": st["facts"], "fact_row": st["fact_row"],
                "flags": st["flags"], "flag_row": st["flag_row"],
                "flag_valid": st["flag_valid"],
            })
        elif op in (8, 9):
            fa = list(st["regs"][dst])
            fb = list(st["regs"][src]) if op == 8 else _r_const(imm)
            frow = alloc_rows([fa, fb])
            hdr["succ0"] = len(work)
            work.append({
                "pc": st["pc"] + 1, "regs": st["regs"], "reg_row": st["reg_row"],
                "facts": st["facts"], "fact_row": st["fact_row"],
                "flags": (fa, fb), "flag_row": frow, "flag_valid": 1,
            })
        elif op == 10:
            fa, fb = st["flags"]
            for side in (0, 1):
                exp_pc = imm if side == 0 else st["pc"] + 1
                if dst in (4, 5):
                    is_eq = (dst == 4 and side == 0) or (dst == 5 and side == 1)
                    if is_eq:
                        r_ge = _r_sub(fa, fb)
                        r_le = _r_sub(fb, fa)
                        if can_refute(st["facts"], r_ge):
                            hdr[f"succ{side}"] = DEAD
                            hdr[f"cert{side}"] = add_cert(st["facts"], r_ge)
                        elif can_refute(st["facts"], r_le):
                            hdr[f"succ{side}"] = DEAD
                            hdr[f"cert{side}"] = add_cert(st["facts"], r_le)
                        else:
                            nfacts = list(st["facts"]) + [r_ge, r_le]
                            nfrow = alloc_rows(nfacts)
                            hdr[f"succ{side}"] = len(work)
                            work.append({
                                "pc": exp_pc, "regs": st["regs"], "reg_row": st["reg_row"],
                                "facts": nfacts, "fact_row": nfrow,
                                "flags": st["flags"], "flag_row": st["flag_row"],
                                "flag_valid": st["flag_valid"],
                            })
                    else:
                        r_lt = _r_sub(fb, fa); r_lt[0] -= 1
                        r_gt = _r_sub(fa, fb); r_gt[0] -= 1
                        if can_refute(st["facts"], r_lt) and can_refute(st["facts"], r_gt):
                            c1 = add_cert(st["facts"], r_lt)
                            c2 = add_cert(st["facts"], r_gt)
                            pair_off = len(certs_buf)
                            certs_buf.extend(struct.pack("<2I", c1, c2))
                            hdr[f"succ{side}"] = DEAD
                            hdr[f"cert{side}"] = pair_off
                        else:
                            hdr[f"succ{side}"] = len(work)
                            work.append({
                                "pc": exp_pc, "regs": st["regs"], "reg_row": st["reg_row"],
                                "facts": st["facts"], "fact_row": st["fact_row"],
                                "flags": st["flags"], "flag_row": st["flag_row"],
                                "flag_valid": st["flag_valid"],
                            })
                else:
                    g_base, g_bias = jcc_guard(dst, side, fa, fb)
                    guard_row = list(g_base); guard_row[0] -= g_bias
                    if can_refute(st["facts"], guard_row):
                        hdr[f"succ{side}"] = DEAD
                        hdr[f"cert{side}"] = add_cert(st["facts"], guard_row)
                    else:
                        nfacts = list(st["facts"]) + [guard_row]
                        nfrow = alloc_rows(nfacts)
                        hdr[f"succ{side}"] = len(work)
                        work.append({
                            "pc": exp_pc, "regs": st["regs"], "reg_row": st["reg_row"],
                            "facts": nfacts, "fact_row": nfrow,
                            "flags": st["flags"], "flag_row": st["flag_row"],
                            "flag_valid": st["flag_valid"],
                        })
        elif op == 11:
            hdr["succ0"] = len(work)
            work.append({
                "pc": imm, "regs": st["regs"], "reg_row": st["reg_row"],
                "facts": st["facts"], "fact_row": st["fact_row"],
                "flags": st["flags"], "flag_row": st["flag_row"],
                "flag_valid": st["flag_valid"],
            })
        elif op == 12:
            g_lo = _r_sub(want_row, st["regs"][0]); g_lo[0] -= 1
            g_hi = _r_sub(st["regs"][0], want_row); g_hi[0] -= 1
            hdr["cert0"] = add_cert(st["facts"], g_lo)
            hdr["cert1"] = add_cert(st["facts"], g_hi)
        state_recs.append(hdr)
        si += 1

    n_states = len(state_recs)
    rows_off = n_states * 64
    want_off = 32 + 128 * 16
    pre_off = want_off + 512
    code_off = pre_off + len(pre_facts) * 512

    prog_b = bytearray()
    prog_b += struct.pack(
        "<IIIIIIII",
        128, n_args, len(pre_facts), n_states, want_off, pre_off, rows_off, code_off,
    )
    for (op, dst, src, imm) in insns:
        prog_b += struct.pack("<IIII", op, dst, src, imm)
    prog_b += _enc_row95(want_row)
    for pf in pre_facts:
        prog_b += _enc_row95(pf)
    for w in words64:
        prog_b += struct.pack("<I", w)

    states_b = bytearray()
    for h in state_recs:
        states_b += struct.pack(
            "<IIIIIIIIII6I",
            h["pc"], h["n_facts"], h["reg_row"], h["flag_row"], h["fact_row"],
            h["flag_valid"], h["succ0"], h["succ1"], h["cert0"], h["cert1"],
            0, 0, 0, 0, 0, 0,
        )
    for r in row_pool:
        states_b += _enc_row95(r)
    return bytes(prog_b), bytes(states_b), bytes(certs_buf), code_off, words64


def _compile_arm64_words(ode_src, fn_name, work_dir):
    sp = os.path.join(work_dir, f"tgt_{fn_name}_arm64.ode")
    with open(sp, "w", encoding="utf-8") as f:
        f.write(ode_src)
    parsed = ode_unified.parse_unified(ode_src, sp, c_abi_fn=fn_name, stores=(STD_DIR,))
    _, compiled = ode_tool.compile_source(sp, target="arm64", parsed=parsed)
    rec = next(c for c in compiled if c["symbol"] == fn_name)
    obj = os.path.join(work_dir, f"tgt_{fn_name}_arm64.o")
    with open(obj, "wb") as f:
        f.write(rec["elf"])
    text = bytes(ode_audit.parse_elf64(rec["elf"])["by_name"][".text"][0]["body"])
    assert len(text) % 4 == 0
    return list(struct.unpack(f"<{len(text) // 4}I", text))


def _pack_stage9_arch(args):
    src_path, arch, obj, prf = args
    tool = os.path.join(LANG, "ode_tool.py")
    r = subprocess.run(
        [
            sys.executable, tool, "pack", src_path,
            "--c-abi", "--fn", "v_verify_arm64_prog95", "--target", arch,
            "--store", STD_DIR, "--store", VER, "--store", TASKS,
            "--out", obj, "--proof", prf,
        ],
        capture_output=True, text=True,
    )
    if r.returncode != 0:
        raise AssertionError(f"Stage 9 pack failed on {arch} (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_STAGE9_CONTRACT, verifier="both",
    )
    return arch, obj, res


@unittest.skipUnless(shutil.which("lake"), "Lean's `lake` is not installed here")
class VerifierStage9Tests(unittest.TestCase):
    def test_stage9_raw_arm64_verifier_dual_and_native(self):
        src_path = os.path.join(VER, "verifier_stage9.ode")
        self.assertTrue(os.path.isfile(src_path))
        with tempfile.TemporaryDirectory(prefix="ode_s9_") as d:
            objs, syms, contract_ids = {}, {}, {}
            tasks = [
                (src_path, arch, os.path.join(d, f"s9_{arch}.o"), os.path.join(d, f"s9_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                for arch, obj, res in pool.map(_pack_stage9_arch, tasks):
                    self.assertEqual(res["verdict"], "shown", f"Stage 9 pack failed on {arch}: {res}")
                    self.assertEqual(res["contract_b32"], EXPECTED_STAGE9_CONTRACT)
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                    self.assertTrue(res["verifiers"]["verify2"]["ok"])
                    self.assertEqual(res["coverage"]["functions"], 64)
                    self.assertEqual(res["coverage"]["hooks"], 0)
                    objs[arch] = obj
                    syms[arch] = res["symbol"]
                    contract_ids[arch] = res["contract_b32"]
            self.assertEqual(contract_ids["x86_64"], contract_ids["arm64"])

            # ---- 4 real Ode programs compiled directly to AArch64 ELF `.text` words ----
            real_programs = [
                (
                    "add3_plus7",
                    3,
                    """\
fn add3_plus7(a: number, b: number, c: number) -> u64
    requires a <= 1000000000, b <= 1000000000, c <= 1000000000
    returns a + b + c + 7
    trace depends on a, b, c
    stack 0
{
    let s1: u64 := a + b
    let s2: u64 := s1 + c
    return s2 + 7
}
""",
                    [
                        [0, 1] + [0] * 30, [10**9, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [10**9, 0, -1] + [0] * 29,
                        [0, 0, 0, 1] + [0] * 28, [10**9, 0, 0, -1] + [0] * 28,
                    ],
                    [7, 1, 1, 1] + [0] * 28,
                ),
                (
                    "guarded_sub_dead",
                    2,
                    """\
fn guarded_sub_dead(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000, b <= a
    returns a - b
    trace depends on a, b
    stack 0
{
    if a < b { return 999 }
    return a - b
}
""",
                    [
                        [0, 1] + [0] * 30, [1000, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [1000, 0, -1] + [0] * 29,
                        [0, 1, -1] + [0] * 29,
                    ],
                    [0, 1, -1] + [0] * 29,
                ),
                (
                    "branch_both_live",
                    2,
                    """\
fn branch_both_live(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns a + b
    trace depends on a, b
    stack 0
{
    if a < b {
        let d: u64 := b - a
        let t: u64 := a + a
        return t + d
    }
    let d2: u64 := a - b
    let t2: u64 := b + b
    return t2 + d2
}
""",
                    [
                        [0, 1] + [0] * 30, [1000, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [1000, 0, -1] + [0] * 29,
                    ],
                    [0, 1, 1] + [0] * 29,
                ),
                (
                    "eq_branch_linear",
                    2,
                    """\
fn eq_branch_linear(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns a + b
    trace depends on a, b
    stack 0
{
    if a != b {
        return a + b
    }
    return a + a
}
""",
                    [
                        [0, 1] + [0] * 30, [1000, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [1000, 0, -1] + [0] * 29,
                    ],
                    [0, 1, 1] + [0] * 29,
                ),
            ]

            cases = []  # (label, pb, sb, cb, expect_ok)
            bundles = {}
            for name, n_args, src_txt, pre_f, want_r in real_programs:
                words = _compile_arm64_words(src_txt, name, d)
                pb, sb, cb, coff, w64 = build_stage9_bundle(words, n_args, pre_f, want_r)
                cases.append((f"real_{name}_raw_arm64", pb, sb, cb, 1))
                bundles[name] = (pb, sb, cb, coff, w64)

            # ---- Self-verification: slice `reg_of`'s ACTUAL compiled AArch64 `.text` straight out of `s9_arm64.o` ----
            reg_o = os.path.join(d, "reg_of_arm64.o")
            reg_p = os.path.join(d, "reg_of_arm64.proof")
            reg_res = ode_audit.pack_verified(
                os.path.join(TASKS, "verifier_arm64_decode_reference.ode"),
                out_obj=reg_o,
                out_proof=reg_p,
                fn_name="reg_of",
                target="arm64",
                c_abi=True,
                verifier="odeverify",
                stores=(TASKS,),
            )
            self.assertEqual(reg_res["verdict"], "shown")
            with open(reg_o, "rb") as f:
                reg_text = bytes(ode_audit.parse_elf64(f.read())["by_name"][".text"][0]["body"])
            with open(objs["arm64"], "rb") as f:
                s9_text = bytes(ode_audit.parse_elf64(f.read())["by_name"][".text"][0]["body"])
            # Confirm `reg_of`'s compiled machine code sits byte-for-byte inside Stage 9's OWN `.text`!
            reg_pos = s9_text.find(reg_text)
            self.assertGreaterEqual(reg_pos, 0, "reg_of machine code not found inside Stage 9's own arm64 .text")
            self.assertEqual(reg_pos % 4, 0)
            self_reg_slice = s9_text[reg_pos:reg_pos + len(reg_text)]
            self_reg_words = list(struct.unpack(f"<{len(self_reg_slice) // 4}I", self_reg_slice))

            # Verify ALL 4 disjoint regions covering 100% of `reg_of`'s contract domain `0 <= r <= 31`:
            self_partitions = [
                ("self_reg_of_0_3",   [[0, 1] + [0] * 30, [3, -1] + [0] * 30],   [0, 1] + [0] * 30),
                ("self_reg_of_4_7",   [[-4, 1] + [0] * 30, [7, -1] + [0] * 30],  [8] + [0] * 31),
                ("self_reg_of_8_11",  [[-8, 1] + [0] * 30, [11, -1] + [0] * 30], [-4, 1] + [0] * 30),
                ("self_reg_of_12_31", [[-12, 1] + [0] * 30, [31, -1] + [0] * 30], [8] + [0] * 31),
            ]
            for label, pf, wr in self_partitions:
                pb, sb, cb, _, _ = build_stage9_bundle(self_reg_words, 1, pf, wr)
                cases.append((label, pb, sb, cb, 1))

            # ---- 10 Adversarial Raw-Machine-Code, Header, Witness, and Certificate Attacks (ALL MUST return 0!) ----
            pb_add, sb_add, cb_add, coff_add, w64_add = bundles["add3_plus7"]
            add_rr_idx = next(i for i, w in enumerate(w64_add) if (w >> 21) == 1112 and ((w >> 10) & 63) == 0)
            add_ri_idx = next(i for i, w in enumerate(w64_add) if (w >> 22) == 580)

            # Attack 1: Raw `.text` opcode flip (`add` -> `sub`, toggle bit 30) while witness unchanged
            b1 = bytearray(pb_add)
            struct.pack_into("<I", b1, coff_add + 4 * add_rr_idx, w64_add[add_rr_idx] ^ (1 << 30))
            cases.append(("atk01_raw_opcode_flip", bytes(b1), sb_add, cb_add, 0))

            # Attack 2: Raw `.text` immediate bit-flip (`#7` -> `#8` in `add3_plus7`)
            b2 = bytearray(pb_add)
            struct.pack_into("<I", b2, coff_add + 4 * add_ri_idx, w64_add[add_ri_idx] + (1 << 10))
            cases.append(("atk02_raw_imm_bitflip", bytes(b2), sb_add, cb_add, 0))

            # Attack 3: Raw `.text` register bit-flip (`Rd` changed from `x0` to `x1`)
            b3 = bytearray(pb_add)
            w_orig = w64_add[add_rr_idx]
            w_reg_flip = (w_orig & ~31) | (((w_orig & 31) ^ 1) & 31)
            struct.pack_into("<I", b3, coff_add + 4 * add_rr_idx, w_reg_flip)
            cases.append(("atk03_raw_reg_bitflip", bytes(b3), sb_add, cb_add, 0))

            # Attack 4: Unknown AArch64 opcode word (`0x00000000` UDF) in unreachable padding slot 63
            b4 = bytearray(pb_add)
            struct.pack_into("<I", b4, coff_add + 4 * 63, 0x00000000)
            cases.append(("atk04_raw_unknown_opcode_pad", bytes(b4), sb_add, cb_add, 0))

            # Attack 5: Raw out-of-range branch target (`b +1` from slot 63 -> slot 64)
            b5 = bytearray(pb_add)
            struct.pack_into("<I", b5, coff_add + 4 * 63, 0x14000001)
            cases.append(("atk05_raw_oob_branch_target", bytes(b5), sb_add, cb_add, 0))

            # Attack 6: Tamper candidate Stage-8 decoded record without changing raw `.text`
            b6 = bytearray(pb_add)
            b6[32 + 16] ^= 1
            cases.append(("atk06_witness_rec_tamper", bytes(b6), sb_add, cb_add, 0))

            # Attack 7: Reserved-zero `a_imm` field (`+12`) set non-zero in candidate record
            b7 = bytearray(pb_add)
            struct.pack_into("<I", b7, 32 + 12, 1)
            cases.append(("atk07_witness_a_imm_nonzero", bytes(b7), sb_add, cb_add, 0))

            # Attack 8: Header `n_insns != 128`
            b8 = bytearray(pb_add)
            struct.pack_into("<I", b8, 0, 127)
            cases.append(("atk08_header_n_insns_wrong", bytes(b8), sb_add, cb_add, 0))

            # Attack 9: Header `code_off` out of bounds (`code_off + 256 > pn`)
            b9 = bytearray(pb_add)
            struct.pack_into("<I", b9, 28, len(pb_add) - 252)
            cases.append(("atk09_header_code_off_oob", bytes(b9), sb_add, cb_add, 0))

            # Attack 10: Valid raw `.text` + matching records, BUT corrupted Stage-8 overflow certificate
            n_st_add = struct.unpack_from("<I", pb_add, 12)[0]
            add_si = next(
                i for i in range(n_st_add)
                if struct.unpack_from("<I", pb_add, 32 + struct.unpack_from("<I", sb_add, i * 64)[0] * 16)[0] in (3, 4)
            )
            sb10 = bytearray(sb_add)
            struct.pack_into("<I", sb10, add_si * 64 + 36, 0)
            cases.append(("atk10_valid_raw_corrupt_s8_cert", pb_add, bytes(sb10), cb_add, 0))

            n_pos = sum(1 for c in cases if c[4] == 1)
            n_atk = sum(1 for c in cases if c[4] == 0)
            self.assertEqual(n_pos, 8)
            self.assertEqual(n_atk, 10)

            manifest = []
            for idx, (label, pb, sb, cb, exp) in enumerate(cases):
                pp = os.path.join(d, f"c{idx}_p.bin")
                sp = os.path.join(d, f"c{idx}_s.bin")
                cp = os.path.join(d, f"c{idx}_c.bin")
                with open(pp, "wb") as f:
                    f.write(pb)
                with open(sp, "wb") as f:
                    f.write(sb)
                with open(cp, "wb") as f:
                    f.write(cb)
                manifest.append((label, pp, len(pb), sp, len(sb), cp, len(cb), exp))

            def stage9_c_body(fn_call):
                lines = [
                    "    struct timespec t0, t1;",
                    "    clock_gettime(CLOCK_MONOTONIC, &t0);",
                ]
                for label, pp, pn, sp, sn, cp, cn, exp in manifest:
                    lines.append(f"    {{ /* {label} (expect {exp}) */")
                    lines.append(f'        uint8_t *pb = read_all("{pp}", {pn});')
                    lines.append(f'        uint8_t *sb = read_all("{sp}", {sn});')
                    lines.append(f'        uint8_t *cb = read_all("{cp}", {cn});')
                    lines.append(f"        uint64_t got = {fn_call}(pb, {pn}, sb, {sn}, cb, {cn});")
                    lines.append(
                        f'        if (got != {exp}ULL) {{ fprintf(stderr, "FAIL {label}: got=%llu want={exp}\\n", '
                        f"(unsigned long long)got); return 1; }}"
                    )
                    lines.append("        free(pb); free(sb); free(cb);")
                    lines.append("    }")
                lines.append("    clock_gettime(CLOCK_MONOTONIC, &t1);")
                lines.append("    double ms = (t1.tv_sec - t0.tv_sec) * 1000.0 + (t1.tv_nsec - t0.tv_nsec) / 1e6;")
                lines.append(
                    f'    fprintf(stderr, "stage9_native: {n_pos}/{n_pos} raw ARM64 + self-check + '
                    f'{n_atk}/{n_atk} attacks OK in %.3f ms\\n", ms);'
                )
                return "\n".join(lines)

            read_helper = """
static uint8_t *read_all(const char *path, size_t n) {
    uint8_t *buf = (uint8_t *)malloc(n ? n : 1);
    FILE *fp = fopen(path, "rb");
    if (!buf || !fp || (n && fread(buf, 1, n, fp) != n)) exit(2);
    fclose(fp);
    return buf;
}
"""
            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            if IS_LINUX_X86 and cc:
                sym = syms["x86_64"]
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
uint64_t {sym}(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
{read_helper}
int main(void) {{
{stage9_c_body(sym)}
    puts("verifier_stage9_x86: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s9.c")
                exe_p = os.path.join(d, "run_s9")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run([cc, "-O1", "-o", exe_p, c_p, objs["x86_64"]], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage9_x86: OK")
                if r.stderr.strip():
                    print(r.stderr.strip(), file=sys.stderr)

            if IS_MAC_ARM and shutil.which("clang"):
                with open(objs["arm64"], "rb") as f:
                    b = f.read()
                _, _, _, _, _, _, e_shoff, _, _, _, _, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(
                    "<16sHHIQQQIHHHHHH", b, 0
                )
                secs = [
                    struct.unpack_from("<IIQQQQI", b, e_shoff + i * e_shentsize)
                    for i in range(e_shnum)
                ]
                shstr_off = secs[e_shstrndx][4]
                sname = lambda idx: b[shstr_off + idx:b.index(0, shstr_off + idx)].decode("ascii", "replace")
                tb, eoff, sv = b"", 0, {}
                for sn, st, _, _, so, sz, sl in secs:
                    if sname(sn) == ".text":
                        tb = b[so:so + sz]
                    elif st == 2:
                        stro = secs[sl][4]
                        for idx, pos in enumerate(range(so, so + sz, 24)):
                            nm, _, _, _, val, _ = struct.unpack_from("<IBBHQQ", b, pos)
                            sv[idx] = val
                            if b[stro + nm:b.index(0, stro + nm)].decode("ascii", "replace") == syms["arm64"]:
                                eoff = val
                buf = bytearray(tb)
                for sn, st, _, _, so, sz, _ in secs:
                    if st == 4 and sname(sn) == ".rela.text":
                        for pos in range(so, so + sz, 24):
                            ro, ri, ra = struct.unpack_from("<QQq", b, pos)
                            if (ri & 0xFFFFFFFF) in (282, 283):
                                imm26 = (((sv[ri >> 32] + ra) - ro) >> 2) & 0x03FFFFFF
                                ins = struct.unpack_from("<I", buf, ro)[0]
                                struct.pack_into("<I", buf, ro, (ins & 0xFC000000) | imm26)
                bin_p = os.path.join(d, "s9_arm64.bin")
                with open(bin_p, "wb") as bf:
                    bf.write(bytes(buf))
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
typedef uint64_t (*s9_fn_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
{read_helper}
static s9_fn_t load_jit(const char *path, size_t n, size_t entry_off) {{
    uint8_t *tmp = read_all(path, n);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) exit(2);
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (s9_fn_t)((uint8_t *)p + entry_off);
}}
int main(void) {{
    s9_fn_t fn_s9 = load_jit("{bin_p}", {len(buf)}, {eoff});
{stage9_c_body("fn_s9")}
    puts("verifier_stage9_arm64: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s9_arm64.c")
                exe_p = os.path.join(d, "run_s9_arm64")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage9_arm64: OK")
                if r.stderr.strip():
                    print(r.stderr.strip(), file=sys.stderr)


if __name__ == "__main__":
    unittest.main()
