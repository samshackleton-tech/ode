#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 22 (`verifier_stage22.ode`).

Stage 22 (`v_verify_selfhost22_elf64`) composes Stages 8..21 by BLAKE3 digest
and upgrades Bob's self-verifying Ode-in-Ode verifier to 100.00% self-decoding
on BOTH x86-64 AND AArch64:
  1. Complete AArch64 register coverage (`x0..x15 | x19..x28`) across ALU,
     comparison, bit/shift, `csel`, `mov32`, `movk`, displaced byte/32/64-bit
     loads & stores, and 24-slot SP-relative loads & stores.
  2. Wide 64-bit immediate shifts (`lsl #1..62` with exact 95-bit scaling and
     Farkas `[0, 2^64)` non-overflow certificates; `lsr #1..63` with sound
     post-shift upper-bound tightening).
  3. Sound AAPCS64 callee-saved register frame tracking (`x19..x28`, 21-bit
     `arm_cs = saved10 | (dirty10 << 10) | (lr_base << 20)` + `hi_rv10` +
     `hi_pm10` + 10-row `hi_rows` sidecar at `tbuf[12]`):
       - canonical callee-save slots (`slot = lr_base + (r - 19)`),
       - protected slot disjointness (local stack spills cannot overwrite LR
         or saved callee-save slots),
       - no writes to `x19..x28` before saving,
       - `x19..x28` preserved across `bl` calls,
       - `dirty == 0` at `add sp` and `arm_cs == 0` at `ret`.
  4. Zero x86-64 duplication: x86-64 (and low-reg-only AArch64) delegates
     directly to Stage 21 (`s21.v_verify_mod21_arch`).
  5. Complete dual-ISA self-decoding: `402/402` functions (`67,737/67,737`
     x86-64 instructions AND `82,430/82,430` AArch64 words = `100.00%`,
     0 misses on BOTH ISAs) of Stage 22's own ELF64 binaries.
"""

import concurrent.futures
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LANG = os.path.join(ROOT, "lang")
KCHECK = os.path.join(ROOT, "kcheck")
TASKS = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
VER = os.path.join(HERE, "examples", "verifier")
for _p in (HERE, LANG, KCHECK):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ode_audit
import ode_canon

from test_verifier_stage9 import (
    _build_farkas_cert, _enc_row95,
    _r_const, _r_var, _r_add, _r_sub, _r_neg,
)
from test_verifier_stage13 import (
    _append_aligned, _jcc_guard_rows, _r_ge, _r_le, _run_native_cases,
)
from test_verifier_stage14 import (
    _build_call16_cert, _build_place16_cert, _compile_multi_elf, _m,
)
from test_verifier_stage16 import (
    IS_LINUX_X86, IS_MAC_ARM,
    OP_LDRB_MEM, OP_AND_REG, OP_AND_IMM, OP_SHR_IMM,
    pack_stage16_proof_container,
    _pub_set_bit, _cert_le_const, _cert_ge_const, _cert_ldrb_bounds,
    _buf_pre_facts,
)
from test_verifier_stage17 import (
    OP_LDR_U32_MEM, TBUF16_MAGIC,
    _entry_reg_valid, _cert_ldr32_bounds,
    _build_call_bufs17_cert, _build_call_range_cert,
)
from test_verifier_stage18 import OP_SHL_IMM, _r_scale
from test_verifier_stage19 import (
    OP_STRB_MEM, OP_STR_U32_MEM, OP_CSEL,
    _norm_bufs19, build_expected_contract19,
    _build_csel19_cert,
)
from test_verifier_stage20 import (
    OP_STACK_STR, OP_STACK_LDR,
    _cert_disp_mem_bounds20, _pack_single_ode,
    _build_stack_disp_subject, _build_hash_eq_ct_subject, _build_adler32_subject,
)
from test_verifier_stage21 import (
    OP_LDR_U64_MEM, OP_STR_U64_MEM, OP_MOV32, OP_MOVK,
    _cert_mem_bounds21, _build_stack_place21_cert,
    _build_selfhost21_subject, _scan_x86_elf_decode21,
    build_stage21_module_bundle,
)

STAGE22_SRC = os.path.join(VER, "verifier_stage22.ode")
SUBJ22_SRC = os.path.join(VER, "verifier_selfhost_subject22.ode")
EXPECTED_STAGE22_CONTRACT = "4y6q436cneahhjsn56cjwx24mwlag73erzofbtskt4mjzcwhr2lq"
EXPECTED_SUBJ22_CONTRACT = "u4m3uguiv4whhosusxtpwy3sxdprbrtajjsz3qzd7qdionf4dfba"


def _is_arm_reg22(r):
    return r < 16 or (19 <= r <= 28)


def _arm_cond22(c):
    return {3: 0, 2: 1, 9: 2, 8: 3, 0: 4, 1: 5}.get(c, 6)


def _arm_cs_saved(cs):
    return cs & 1023


def _arm_cs_dirty(cs):
    return (cs >> 10) & 1023


def _arm_cs_lrb(cs):
    return (cs >> 20) & 1


def _decode_arm64_word_s22(w, wi, call_reloc_map):
    """Exact mirror of Stage 22's `arm64_word_matches22_b` (`s19+s20+s21+ext22`).

    Returns a 2-tuple `(rec0, rec1)` of 4-tuples `(op, a, b, imm)` or `None`.
    """
    nop = (13, 0, 0, 0)
    if w == 0xD503201F:
        return (nop, nop)
    if w == 0xD65F03C0:
        return (nop, (12, 0, 0, 0))
    if (w >> 26) == 0x05:
        off = w & 0x3FFFFFF
        if off >= 0x2000000:
            off -= 0x4000000
        return (nop, (11, 0, 0, (wi + off) * 2))
    if (w >> 26) == 0x25:
        assert wi * 4 in call_reloc_map, f"missing BL reloc at word {wi}"
        return (nop, (18, 0, 0, call_reloc_map[wi * 4]))
    if (w & 0xFF000010) == 0x54000000:
        cc = _arm_cond22(w & 15)
        if cc < 6:
            off = (w >> 5) & 0x7FFFF
            if off >= 0x40000:
                off -= 0x80000
            return (nop, (10, cc, 0, (wi + off) * 2))
    # SP sub/add (#k*16, k in 1..255) & LR str/ldr (#k*8, k in 0..23)
    if (w & 0xFFC00FFF) in (0xD10003FF, 0x910003FF):
        imm12 = (w >> 10) & 0xFFF
        if 16 <= imm12 <= 4080 and (imm12 % 16) == 0:
            return (nop, ((14 if (w >> 30) & 1 else 15), 0, 0, imm12))
    if (w & 0xFFC003FF) in (0xF90003FE, 0xF94003FE):
        k = (w >> 10) & 0xFFF
        if k < 24:
            return (nop, ((16 if ((w >> 22) & 1) == 0 else 17), 0, 0, k * 8))
    # SP-relative 64-bit store/load (slots 0..23, x0..x15 | x19..x28)
    if (w >> 22) in (996, 997) and ((w >> 5) & 31) == 31:
        rt, k = w & 31, (w >> 10) & 0xFFF
        if _is_arm_reg22(rt) and k < 24:
            return (((OP_STACK_STR if (w >> 22) == 996 else OP_STACK_LDR), rt, 0, k), nop)
    return _decode_arm64_word_s22_ops(w)


def _decode_arm64_word_s22_ops(w):
    """ALU, bit/shift, csel, mov32/movk, and memory rules of `arm64_word_ext22`."""
    nop = (13, 0, 0, 0)
    rd, rn, rm = w & 31, (w >> 5) & 31, (w >> 16) & 31
    # ALU: movz, mov, add/sub reg/imm, cmp reg/imm
    if (w >> 21) == 1684 and _is_arm_reg22(rd):
        return (nop, (1, rd, 0, (w >> 5) & 0xFFFF))
    if (w >> 21) == 1360 and ((w >> 5) & 2047) == 31 and _is_arm_reg22(rd) and _is_arm_reg22(rm):
        return (nop, (2, rd, rm, 0))
    if (w >> 21) == 1112 and ((w >> 10) & 63) == 0 and _is_arm_reg22(rd) and _is_arm_reg22(rn) and _is_arm_reg22(rm):
        if rd == rm and rd != rn:
            return ((2, rd, rm, 0), (3, rd, rn, 0))
        return ((2, rd, rn, 0), (3, rd, rm, 0))
    if (w >> 22) == 580 and (w & 1023) != 1023 and _is_arm_reg22(rd) and _is_arm_reg22(rn):
        return ((2, rd, rn, 0), (4, rd, 0, (w >> 10) & 0xFFF))
    if (w >> 21) == 1624 and ((w >> 10) & 63) == 0 and _is_arm_reg22(rd) and _is_arm_reg22(rn) and _is_arm_reg22(rm):
        if rd == rm and rd != rn:
            return None
        return ((2, rd, rn, 0), (5, rd, rm, 0))
    if (w >> 22) == 836 and (w & 1023) != 1023 and _is_arm_reg22(rd) and _is_arm_reg22(rn):
        return ((2, rd, rn, 0), (6, rd, 0, (w >> 10) & 0xFFF))
    if (w >> 21) == 1880 and ((w >> 10) & 63) == 0 and rd == 31 and _is_arm_reg22(rn) and _is_arm_reg22(rm):
        return (nop, (8, rn, rm, 0))
    if (w >> 22) == 964 and rd == 31 and _is_arm_reg22(rn):
        return (nop, (9, rn, 0, (w >> 10) & 0xFFF))
    # Bit / shift / csel / mov32 / movk
    if (w >> 21) == 1104 and ((w >> 10) & 63) == 0 and _is_arm_reg22(rd) and _is_arm_reg22(rn) and _is_arm_reg22(rm):
        if rd == rm and rd != rn:
            return None
        return ((2, rd, rn, 0), (OP_AND_REG, rd, rm, 0))
    if (w >> 10) == 2396167 and _is_arm_reg22(rd) and _is_arm_reg22(rn):
        return ((2, rd, rn, 0), (OP_AND_IMM, rd, 0, 255))
    if (w >> 22) == 845 and _is_arm_reg22(rd) and _is_arm_reg22(rn):
        imms, immr = (w >> 10) & 63, (w >> 16) & 63
        if imms == 63 and 1 <= immr <= 63:
            return ((2, rd, rn, 0), (OP_SHR_IMM, rd, 0, immr))
        if 1 <= imms <= 62 and immr == imms + 1:
            return ((OP_SHL_IMM, rd, rn, 63 - imms), nop)
    if (w >> 21) == 1236 and ((w >> 10) & 3) == 0 and _is_arm_reg22(rd) and _is_arm_reg22(rn) and _is_arm_reg22(rm):
        cc = _arm_cond22((w >> 12) & 15)
        if cc < 6:
            return ((OP_CSEL, rd, rn, rm * 16 + cc), nop)
    if (w >> 21) == 336 and ((w >> 5) & 2047) == 31 and _is_arm_reg22(rd) and _is_arm_reg22(rm):
        return ((OP_MOV32, rd, rm, 0), nop)
    if (w >> 23) == 485 and ((w >> 21) & 3) >= 1 and _is_arm_reg22(rd):
        return ((OP_MOVK, rd, (w >> 21) & 3, (w >> 5) & 0xFFFF), nop)
    # Displaced byte / 32-bit / 64-bit loads & stores
    imm12 = (w >> 10) & 0xFFF
    if (w >> 22) == 229 and _is_arm_reg22(rd) and _is_arm_reg22(rn):
        return ((OP_LDRB_MEM, rd, rn, imm12), nop)
    if (w >> 22) == 228 and _is_arm_reg22(rd) and _is_arm_reg22(rn):
        return ((OP_STRB_MEM, rn, rd, imm12), nop)
    if (w >> 22) == 741 and _is_arm_reg22(rd) and _is_arm_reg22(rn) and imm12 <= 1023:
        return ((OP_LDR_U32_MEM, rd, rn, imm12 * 4), nop)
    if (w >> 22) == 740 and _is_arm_reg22(rd) and _is_arm_reg22(rn) and imm12 <= 1023:
        return ((OP_STR_U32_MEM, rn, rd, imm12 * 4), nop)
    if (w >> 22) == 997 and _is_arm_reg22(rd) and _is_arm_reg22(rn) and imm12 <= 511:
        return ((OP_LDR_U64_MEM, rd, rn, imm12 * 8), nop)
    if (w >> 22) == 996 and _is_arm_reg22(rd) and _is_arm_reg22(rn) and imm12 <= 511:
        return ((OP_STR_U64_MEM, rn, rd, imm12 * 8), nop)
    return None


def _decode_arm64_fn_s22(code_bytes, call_reloc_map):
    """Decode an entire AArch64 function into 2-IR-record-per-word Stage 22 IR."""
    assert len(code_bytes) % 4 == 0
    insns = []
    for wi in range(len(code_bytes) // 4):
        w = struct.unpack_from("<I", code_bytes, wi * 4)[0]
        pair = _decode_arm64_word_s22(w, wi, call_reloc_map)
        if pair is None:
            raise AssertionError(f"arm64 Stage-22 decode failed at word {wi} (0x{w:08x})")
        insns.extend(pair)
    return insns


def _scan_arm64_elf_decode22(elf_path):
    """Scan every function in an AArch64 ELF64 `.o` using Stage 22's exact decoder."""
    with open(elf_path, "rb") as f:
        elf = f.read()
    parsed = ode_audit.parse_elf64(elf)
    tsec = parsed["by_name"][".text"][0]
    text = elf[tsec["offset"]:tsec["offset"] + tsec["size"]]
    fns = [s for s in parsed["symbols"] if s["shndx"] == tsec["idx"] and s["size"] > 0]
    ok_fns, tot_words, misses = 0, 0, []
    for sym in fns:
        code = text[sym["value"]:sym["value"] + sym["size"]]
        fn_ok = True
        for wi in range(len(code) // 4):
            w = struct.unpack_from("<I", code, wi * 4)[0]
            tot_words += 1
            rmap = {wi * 4: 0} if (w >> 26) == 0x25 else {}
            if _decode_arm64_word_s22(w, wi, rmap) is None:
                misses.append((sym["name"], wi * 4, f"0x{w:08x}"))
                fn_ok = False
        if fn_ok:
            ok_fns += 1
    return ok_fns, len(fns), tot_words, misses


def _build_arm64_hi_fn_states22(insns, fn_spec, all_specs, certs_buf):
    """Build Stage-22 AArch64 Prog + States (with `hi_rows`) + `tbuf` sidecar.

    Tracks `x0..x15` (`regs`, `rv`, `pm`) AND `x19..x28` (`hregs`, `hrv`, `hpm`,
    21-bit `arm_cs = saved10 | (dirty10 << 10) | (lr_base << 20)`), plus 24-slot
    local stack (`sv`, `spub`, `srows`) disjoint from protected LR & callee-save slots.
    """
    n_args = fn_spec["n_args"]
    bufs = _norm_bufs19(fn_spec.get("bufs", []))
    bufs3 = [(bl, ll, bp) for (bl, ll, bp, _brw) in bufs]
    use_range = 1 if fn_spec.get("use_range_want", False) else 0
    wlo = fn_spec.get("want_lo", 0)
    whi = fn_spec.get("want_hi", 0)
    want = fn_spec.get("want_row", [0] * 32)
    pre_facts = fn_spec.get("pre_facts", [])
    places = fn_spec["build_places"](insns) if "build_places" in fn_spec else {}
    call_buf_map = fn_spec.get("call_buf_map", {})
    ldrb_idx = fn_spec.get("ldrb_buf_idx", {})
    ldr32_idx = fn_spec.get("ldr32_buf_idx", {})
    ldr64_idx = fn_spec.get("ldr64_buf_idx", {})
    strb_idx = fn_spec.get("strb_buf_idx", {})
    str32_idx = fn_spec.get("str32_buf_idx", {})
    str64_idx = fn_spec.get("str64_buf_idx", {})
    and_hi = fn_spec.get("and_hi_map", {})
    shr_hi = fn_spec.get("shr_hi_map", {})
    csel_b = fn_spec.get("csel_bounds", {})
    mov32_exact = set(fn_spec.get("mov32_exact_pcs", ()))
    allow_oob = fn_spec.get("allow_dummy_oob", False)
    use_stack = fn_spec.get("use_stack_sidecar", False)

    row_pool = [[0] * 32]
    hi_pool = [[0] * 32 for _ in range(10)]

    def alloc_rows(rows):
        idx = len(row_pool)
        row_pool.extend([list(r) for r in rows])
        return idx

    def alloc_hrows(hrows):
        idx = len(hi_pool)
        hi_pool.extend([list(r) for r in hrows])
        return idx

    def get_reg(regs, hregs, r):
        return regs[r] if r < 16 else hregs[r - 19]

    def get_pub(pm, hpm, r):
        return ((pm >> r) & 1) if r < 16 else ((hpm >> (r - 19)) & 1)

    def write_dst(regs, hregs, rv, hrv, pm, hpm, arm_cs, dst, row, dpub):
        if dst < 16:
            nr = [list(x) for x in regs]
            nr[dst] = list(row)
            return nr, hregs, rv | (1 << dst), hrv, _pub_set_bit(pm, dst, dpub), hpm, arm_cs, None
        j = dst - 19
        assert 0 <= j < 10 and (allow_oob or ((arm_cs >> j) & 1) == 1), f"write to x{dst} before save (cs={arm_cs:#x})"
        nh = [list(x) for x in hregs]
        nh[j] = list(row)
        return regs, nh, rv, hrv | (1 << j), pm, _pub_set_bit(hpm, j, dpub), arm_cs | (1 << (10 + j)), None

    init_regs = [_r_var(k + 1) for k in range(16)]
    zero_hrows = [[0] * 32 for _ in range(10)]
    zero_srows = [[0] * 32 for _ in range(24)]
    zero_sri = alloc_rows(zero_srows)
    nodes, tstates, sstates, hstates, work = [], [], [], [], []

    def add_node(pc, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                 sv=0, spub=0, srows=None, sri=None, arm_cs=0, hrv=0, hpm=0, hri=None,
                 reg_row=None, fact_row=None):
        rr = alloc_rows(regs) if reg_row is None else reg_row
        frow = alloc_rows(facts) if (fact_row is None and facts) else (fact_row or 0)
        sr = zero_srows if srows is None else srows
        s_idx = (zero_sri if srows is None else alloc_rows(sr)) if sri is None else sri
        h_idx = (0 if hrv == 0 else alloc_hrows(hregs)) if hri is None else hri
        si = len(nodes)
        nodes.append({
            "pc": pc, "n_facts": len(facts), "reg_row": rr, "flags_row": fr,
            "fact_row": frow, "flags_valid": fv, "succ0": 0xFFFFFFFF, "succ1": 0xFFFFFFFF,
            "cert0": 0, "cert1": 0, "is_place": 0, "place_off": 0, "meas_row": 0,
            "frame_id": fid, "reg_valid": rv, "frame_mask": fm,
            "_regs": regs, "_hregs": hregs, "_facts": facts, "_pm": pm, "_fp": fp,
            "_nv": nv, "_sv": sv, "_spub": spub, "_srows": sr, "_sri": s_idx,
            "_arm_cs": arm_cs, "_hrv": hrv, "_hpm": hpm, "_hri": h_idx,
        })
        tstates.append([pm, fp, nv, 0])
        sstates.append([sv, spub, s_idx, 0])
        hstates.append([arm_cs, hrv, hpm, h_idx])
        return si

    def step_to(pc, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                sv, spub, srows, sri, arm_cs, hrv, hpm, hri=None, reg_row=None, fact_row=None):
        si = add_node(pc, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                      sv, spub, srows, sri, arm_cs, hrv, hpm, hri,
                      reg_row=reg_row, fact_row=fact_row)
        work.append(si)
        return si

    def expand(si):
        nd = nodes[si]
        pc = nd["pc"]
        regs, hregs, facts = nd["_regs"], nd["_hregs"], nd["_facts"]
        fv, fr, fid, rv, fm = nd["flags_valid"], nd["flags_row"], nd["frame_id"], nd["reg_valid"], nd["frame_mask"]
        pm, fp, nv = nd["_pm"], nd["_fp"], nd["_nv"]
        sv, spub, srows, sri = nd["_sv"], nd["_spub"], nd["_srows"], nd["_sri"]
        arm_cs, hrv, hpm, hri = nd["_arm_cs"], nd["_hrv"], nd["_hpm"], nd["_hri"]
        rr, frow = nd["reg_row"], nd["fact_row"]
        op, a, b, imm = insns[pc]
        if op == 13:
            nd["succ0"] = step_to(pc + 1, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                                  sv, spub, srows, sri, arm_cs, hrv, hpm, hri, reg_row=rr, fact_row=frow)
        elif op == 12:
            assert arm_cs == 0, f"ret with arm_cs={arm_cs:#x}"
            if use_range == 0:
                g0 = _r_sub(regs[0], want); g0[0] -= 1
                g1 = _r_sub(want, regs[0]); g1[0] -= 1
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g0))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g1))
            else:
                nd["cert0"] = _cert_ge_const(facts, regs[0], wlo, certs_buf)
                nd["cert1"] = _cert_le_const(facts, regs[0], whi, certs_buf)
        elif op in (1, 2, 3, 4, 5, 6, OP_SHL_IMM, OP_MOVK):
            if op == 1:
                row, npb = _r_const(imm), 1
            elif op == 2:
                row, npb = list(get_reg(regs, hregs, b)), get_pub(pm, hpm, b)
            elif op == 3:
                row = _r_add(get_reg(regs, hregs, a), get_reg(regs, hregs, b))
                npb = get_pub(pm, hpm, a) & get_pub(pm, hpm, b)
            elif op == 4:
                row, npb = _r_add(get_reg(regs, hregs, a), _r_const(imm)), get_pub(pm, hpm, a)
            elif op == 5:
                row = _r_sub(get_reg(regs, hregs, a), get_reg(regs, hregs, b))
                npb = get_pub(pm, hpm, a) & get_pub(pm, hpm, b)
            elif op == 6:
                row, npb = _r_sub(get_reg(regs, hregs, a), _r_const(imm)), get_pub(pm, hpm, a)
            elif op == OP_SHL_IMM:
                row, npb = _r_scale(get_reg(regs, hregs, b), 1 << imm), get_pub(pm, hpm, b)
            else:  # OP_MOVK
                row, npb = _r_add(get_reg(regs, hregs, a), _r_const(imm << (b * 16))), get_pub(pm, hpm, a)
            if op in (3, 4, 5, 6, OP_SHL_IMM):
                g_lo = _r_neg(row); g_lo[0] -= 1
                g_hi = list(row); g_hi[0] -= (1 << 64)
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            keep_fl = (op != OP_SHL_IMM) if (a >= 19 or b >= 19 or (op == OP_SHL_IMM and imm > 15)) else (op in (1, 2, OP_MOVK))
            nfv, nfr, nfp = (fv, fr, fp) if keep_fl else (0, 0, 0)
            nr, nh, nrv, nhrv, npm, nhpm, ncs, _ = write_dst(regs, hregs, rv, hrv, pm, hpm, arm_cs, a, row, npb)
            nd["succ0"] = step_to(pc + 1, nr, nh, facts, nfv, nfr, fid, nrv, fm, npm, nfp, nv,
                                  sv, spub, srows, sri, ncs, nhrv, nhpm,
                                  hri=(hri if a < 16 else None),
                                  reg_row=(rr if a >= 19 else None), fact_row=frow)
        elif op in (8, 9):
            fa = list(get_reg(regs, hregs, a))
            fb = list(get_reg(regs, hregs, b)) if op == 8 else _r_const(imm)
            nfr = alloc_rows([fa, fb])
            nfp = (get_pub(pm, hpm, a) & get_pub(pm, hpm, b)) if op == 8 else get_pub(pm, hpm, a)
            nd["succ0"] = step_to(pc + 1, regs, hregs, facts, 1, nfr, fid, rv, fm, pm, nfp, nv,
                                  sv, spub, srows, sri, arm_cs, hrv, hpm, hri, reg_row=rr, fact_row=frow)
        elif op == 11:
            nd["succ0"] = step_to(imm, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                                  sv, spub, srows, sri, arm_cs, hrv, hpm, hri, reg_row=rr, fact_row=frow)
        elif op == 10:
            fa, fb = row_pool[fr], row_pool[fr + 1]
            for side, tgt_pc, s_key, c_key in ((0, imm, "succ0", "cert0"), (1, pc + 1, "succ1", "cert1")):
                g_rows, _ = _jcc_guard_rows(a, fa, fb, side)
                nd[s_key] = step_to(
                    tgt_pc, regs, hregs, facts + g_rows, fv, fr, fid, rv, fm, pm, fp, nv,
                    sv, spub, srows, sri, arm_cs, hrv, hpm, hri,
                    reg_row=rr, fact_row=(frow if not g_rows else None),
                )
                nd[c_key] = 0
        elif op == 14:
            assert arm_cs == 0
            nfm = imm << 16
            nd["succ0"] = step_to(pc + 1, regs, hregs, facts, fv, fr, fid, rv, nfm, pm, fp, nv,
                                  0, 0, zero_srows, zero_sri, 0, hrv, hpm, hri, reg_row=rr, fact_row=frow)
        elif op == 15:
            assert allow_oob or _arm_cs_dirty(arm_cs) == 0, f"add sp with dirty cs={arm_cs:#x}"
            nd["succ0"] = step_to(pc + 1, regs, hregs, facts, fv, fr, fid, rv, 0, pm, fp, nv,
                                  0, 0, zero_srows, zero_sri, 0, hrv, hpm, hri, reg_row=rr, fact_row=frow)
        elif op in (16, 17):
            nfm = ((fm >> 16) << 16) | (imm << 4) | 1
            nd["succ0"] = step_to(pc + 1, regs, hregs, facts, fv, fr, fid, rv, nfm, pm, fp, nv,
                                  sv, spub, srows, sri, arm_cs, hrv, hpm, hri, reg_row=rr, fact_row=frow)
        elif op == 18:
            cspec = all_specs[imm]
            ccm = cspec["clobber_mask"]
            cbufs3 = [(bl, ll, bp) for (bl, ll, bp, _brw) in _norm_bufs19(cspec.get("bufs", []))]
            nrv = (rv & (~ccm & 0xFFFF)) | 1
            npm = _pub_set_bit(pm & (~ccm & 0xFFFF), 0, cspec.get("ret_pub_req", 1))
            nfm = ((fm >> 16) << 16) | (((fm >> 4) & 0xFFF) << 4) | 2
            if cbufs3:
                tstates[si][3] = _build_call_bufs17_cert(
                    regs, init_regs, facts, bufs3, cbufs3, call_buf_map[pc], certs_buf,
                    allow_dummy_oob=allow_oob,
                )
            if not cspec.get("use_range_want", False):
                c_off, r_vec, _ = _build_call16_cert(regs, facts, cspec, 0, certs_buf)
                nd["place_off"] = c_off
                nregs = [list(r) for r in regs]; nregs[0] = r_vec
                nd["succ0"] = step_to(pc + 1, nregs, hregs, facts, 0, 0, fid, nrv, nfm, npm, 0, nv,
                                      sv, spub, srows, sri, arm_cs, hrv, hpm, hri, fact_row=frow)
            else:
                nd["place_off"] = _build_call_range_cert(regs, facts, cspec, 0, certs_buf, allow_dummy_oob=allow_oob)
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[0] = _r_var(v_new)
                nfacts = facts + [_r_ge(_r_var(v_new), _r_const(cspec["want_lo"])),
                                  _r_le(_r_var(v_new), _r_const(cspec["want_hi"]))]
                nd["succ0"] = step_to(pc + 1, nregs, hregs, nfacts, 0, 0, fid, nrv, nfm, npm, 0, v_new,
                                      sv, spub, srows, sri, arm_cs, hrv, hpm, hri)
        else:
            expand_ext(si, nd, pc, op, a, b, imm, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                       sv, spub, srows, sri, arm_cs, hrv, hpm, hri, rr, frow)

    def expand_ext(si, nd, pc, op, a, b, imm, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                   sv, spub, srows, sri, arm_cs, hrv, hpm, hri, rr, frow):
        if op == OP_STACK_STR:
            if a >= 19:
                j = a - 19
                lrb = _arm_cs_lrb(arm_cs) if _arm_cs_saved(arm_cs) != 0 else (1 if (fm & 15) != 0 else 0)
                assert imm == lrb + j, f"non-canonical cs save x{a} at slot {imm} (want {lrb + j})"
                ncs = (_arm_cs_saved(arm_cs) | (1 << j)) | ((_arm_cs_dirty(arm_cs) & ~(1 << j)) << 10) | (lrb << 20)
                nd["succ0"] = step_to(pc + 1, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                                      sv, spub, srows, sri, ncs, hrv, hpm, hri, reg_row=rr, fact_row=frow)
            else:
                nsrows = [list(r) for r in srows]; nsrows[imm] = list(regs[a])
                nsv, nspub = sv | (1 << imm), _pub_set_bit(spub, imm, (pm >> a) & 1)
                nd["succ0"] = step_to(pc + 1, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                                      nsv, nspub, nsrows, None, arm_cs, hrv, hpm, hri, reg_row=rr, fact_row=frow)
        elif op == OP_STACK_LDR:
            if a >= 19:
                j = a - 19
                lrb = _arm_cs_lrb(arm_cs)
                assert ((_arm_cs_saved(arm_cs) >> j) & 1) == 1 and imm == lrb + j
                ndir = _arm_cs_dirty(arm_cs) & ~(1 << j)
                ncs = _arm_cs_saved(arm_cs) | (ndir << 10) | (lrb << 20)
                nhrv, nhpm = hrv & ~(1 << j), hpm & ~(1 << j)
                nd["succ0"] = step_to(pc + 1, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                                      sv, spub, srows, sri, ncs, nhrv, nhpm, hri, reg_row=rr, fact_row=frow)
            else:
                nr, nh, nrv, nhrv, npm, nhpm, ncs, _ = write_dst(
                    regs, hregs, rv, hrv, pm, hpm, arm_cs, a, srows[imm], (spub >> imm) & 1)
                nd["succ0"] = step_to(pc + 1, nr, nh, facts, fv, fr, fid, nrv, fm, npm, fp, nv,
                                      sv, spub, srows, sri, ncs, nhrv, nhpm, hri, fact_row=frow)
        elif op in (OP_LDRB_MEM, OP_LDR_U32_MEM, OP_LDR_U64_MEM):
            bi = (ldrb_idx if op == OP_LDRB_MEM else (ldr32_idx if op == OP_LDR_U32_MEM else ldr64_idx))[pc]
            bl, ll, bp, _brw = bufs[bi]
            tstates[si][3] = bi
            w = 1 if op == OP_LDRB_MEM else (4 if op == OP_LDR_U32_MEM else 8)
            addr_r = get_reg(regs, hregs, b)
            if w == 8:
                c0, c1 = _cert_mem_bounds21(facts, addr_r, init_regs[bl - 1], init_regs[ll - 1], imm, certs_buf, allow_dummy_oob=allow_oob)
            elif imm == 0 and a < 16 and b < 16:
                c0, c1 = (_cert_ldrb_bounds if w == 1 else _cert_ldr32_bounds)(facts, addr_r, init_regs[bl - 1], init_regs[ll - 1], certs_buf)
            else:
                c0, c1 = _cert_disp_mem_bounds20(facts, addr_r, init_regs[bl - 1], init_regs[ll - 1], imm, w, certs_buf, allow_dummy_oob=allow_oob)
            hi_v = 255 if w == 1 else (4294967295 if w == 4 else ((1 << 64) - 1))
            nd["cert0"], nd["cert1"] = c0, c1
            v_new = nv + 1
            nr, nh, nrv, nhrv, npm, nhpm, ncs, _ = write_dst(regs, hregs, rv, hrv, pm, hpm, arm_cs, a, _r_var(v_new), bp)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi_v))]
            nd["succ0"] = step_to(pc + 1, nr, nh, nfacts, 0, 0, fid, nrv, fm, npm, 0, v_new,
                                  sv, spub, srows, sri, ncs, nhrv, nhpm,
                                  hri=(hri if a < 16 else None), reg_row=(rr if a >= 19 else None))
        elif op in (OP_STRB_MEM, OP_STR_U32_MEM, OP_STR_U64_MEM):
            bi = (strb_idx if op == OP_STRB_MEM else (str32_idx if op == OP_STR_U32_MEM else str64_idx))[pc]
            bl, ll, _bp, _brw = bufs[bi]
            tstates[si][3] = bi
            w = 1 if op == OP_STRB_MEM else (4 if op == OP_STR_U32_MEM else 8)
            addr_r = get_reg(regs, hregs, a)
            if w == 8:
                c0, c1 = _cert_mem_bounds21(facts, addr_r, init_regs[bl - 1], init_regs[ll - 1], imm, certs_buf, allow_dummy_oob=allow_oob)
            elif imm == 0 and a < 16 and b < 16:
                c0, c1 = (_cert_ldrb_bounds if w == 1 else _cert_ldr32_bounds)(facts, addr_r, init_regs[bl - 1], init_regs[ll - 1], certs_buf)
            else:
                c0, c1 = _cert_disp_mem_bounds20(facts, addr_r, init_regs[bl - 1], init_regs[ll - 1], imm, w, certs_buf, allow_dummy_oob=allow_oob)
            nd["cert0"], nd["cert1"] = c0, c1
            nd["succ0"] = step_to(pc + 1, regs, hregs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                                  sv, spub, srows, sri, arm_cs, hrv, hpm, hri, reg_row=rr, fact_row=frow)
        elif op in (OP_AND_REG, OP_AND_IMM, OP_SHR_IMM):
            if op == OP_AND_REG:
                hi_cap = and_hi.get(pc, 255)
                src_r = get_reg(regs, hregs, b)
                dpub = get_pub(pm, hpm, a) & get_pub(pm, hpm, b)
                hi_out = hi_cap
            elif op == OP_AND_IMM:
                hi_cap = imm
                src_r = get_reg(regs, hregs, a)
                dpub = get_pub(pm, hpm, a)
                hi_out = imm
            else:  # OP_SHR_IMM
                hi_cap = shr_hi.get(pc, 255)
                src_r = get_reg(regs, hregs, a)
                dpub = get_pub(pm, hpm, a)
                hi_out = 0 if imm >= 16 else (hi_cap >> imm)
            tstates[si][3] = hi_cap
            nd["cert0"] = _cert_ge_const(facts, src_r, 0, certs_buf)
            nd["cert1"] = _cert_le_const(facts, src_r, hi_cap, certs_buf)
            v_new = nv + 1
            nr, nh, nrv, nhrv, npm, nhpm, ncs, _ = write_dst(regs, hregs, rv, hrv, pm, hpm, arm_cs, a, _r_var(v_new), dpub)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi_out))]
            nd["succ0"] = step_to(pc + 1, nr, nh, nfacts, 0, 0, fid, nrv, fm, npm, 0, v_new,
                                  sv, spub, srows, sri, ncs, nhrv, nhpm,
                                  hri=(hri if a < 16 else None), reg_row=(rr if a >= 19 else None))
        elif op == OP_CSEL:
            rf = imm >> 4
            lo_row, hi_row = csel_b[pc]
            nd["place_off"] = _build_csel19_cert(facts, get_reg(regs, hregs, b), get_reg(regs, hregs, rf),
                                                 lo_row, hi_row, certs_buf, allow_dummy=allow_oob)
            v_new = nv + 1
            dst_p = 1 if (fp == 1 and get_pub(pm, hpm, b) == 1 and get_pub(pm, hpm, rf) == 1) else 0
            nr, nh, nrv, nhrv, npm, nhpm, ncs, _ = write_dst(regs, hregs, rv, hrv, pm, hpm, arm_cs, a, _r_var(v_new), dst_p)
            nfacts = facts + [_r_sub(_r_var(v_new), lo_row), _r_sub(hi_row, _r_var(v_new))]
            nd["succ0"] = step_to(pc + 1, nr, nh, nfacts, fv, fr, fid, nrv, fm, npm, fp, v_new,
                                  sv, spub, srows, sri, ncs, nhrv, nhpm,
                                  hri=(hri if a < 16 else None), reg_row=(rr if a >= 19 else None))
        elif op == OP_MOV32:
            dpub = get_pub(pm, hpm, b)
            src_r = get_reg(regs, hregs, b)
            g_lo = _r_neg(src_r); g_lo[0] -= 1
            g_hi = list(src_r); g_hi[0] -= (1 << 32)
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            nr, nh, nrv, nhrv, npm, nhpm, ncs, _ = write_dst(regs, hregs, rv, hrv, pm, hpm, arm_cs, a, src_r, dpub)
            nd["succ0"] = step_to(pc + 1, nr, nh, facts, fv, fr, fid, nrv, fm, npm, fp, nv,
                                  sv, spub, srows, sri, ncs, nhrv, nhpm,
                                  hri=(hri if a < 16 else None), reg_row=(rr if a >= 19 else None), fact_row=frow)
        else:
            raise AssertionError(f"unknown op={op} at pc={pc}")

    rv0 = _entry_reg_valid(n_args, 0)
    pm0 = fn_spec["init_pub_mask"]
    step_to(0, init_regs, zero_hrows, list(pre_facts), 0, 0, 0, rv0, 0, pm0, 0, 16,
            0, 0, zero_srows, zero_sri, 0, 0, 0, 0)
    while work:
        expand(work.pop(0))

    rows_off = len(nodes) * 64
    want_off = 32 + len(insns) * 16
    pre_off = want_off + 512
    prog = bytearray(struct.pack(
        "<8I", len(insns), n_args, len(pre_facts), len(nodes), want_off, pre_off, rows_off, 0
    ))
    for op, a, b, imm in insns:
        prog += struct.pack("<4I", op, a, b, imm)
    prog += _enc_row95(want)
    for pf in pre_facts:
        prog += _enc_row95(pf)

    hi_rows_off = rows_off + len(row_pool) * 512
    states = bytearray(hi_rows_off + len(hi_pool) * 512)
    for i, nd in enumerate(nodes):
        struct.pack_into(
            "<16I", states, i * 64,
            nd["pc"], nd["n_facts"], nd["reg_row"], nd["flags_row"],
            nd["fact_row"], nd["flags_valid"], nd["succ0"], nd["succ1"],
            nd["cert0"], nd["cert1"], nd["is_place"], nd["place_off"],
            nd["meas_row"], nd["frame_id"], nd["reg_valid"], nd["frame_mask"],
        )
    for i, row in enumerate(row_pool):
        states[rows_off + i * 512:rows_off + (i + 1) * 512] = _enc_row95(row)
    for i, row in enumerate(hi_pool):
        states[hi_rows_off + i * 512:hi_rows_off + (i + 1) * 512] = _enc_row95(row)
    return bytes(prog), bytes(states), {
        "nodes": nodes, "insns": insns, "tstates": tstates,
        "sstates": sstates, "hstates": hstates, "hi_rows_off": hi_rows_off,
        "use_stack": use_stack, "use_hi": True,
    }


def build_stage22_module_bundle(elf_bytes, fn_specs, is_x86):
    """Build a Stage-22 multi-function bundle.

    Delegates verbatim to `build_stage21_module_bundle` when `is_x86 == 1` or
    no function enables `use_hi_sidecar`; otherwise emits the Stage-22
    AArch64 `tbuf[12]` high-register / AAPCS64 callee-save sidecar.
    """
    if is_x86 == 1 or not any(sp.get("use_hi_sidecar", False) for sp in fn_specs):
        return build_stage21_module_bundle(elf_bytes, fn_specs, is_x86)
    parsed = ode_audit.parse_elf64(elf_bytes)
    tsec = parsed["by_name"][".text"][0]
    sym_sec = parsed["by_name"][".symtab"][0]
    rela_sec = parsed["by_name"].get(".rela.text", [None])[0]
    text_bytes = elf_bytes[tsec["offset"]:tsec["offset"] + tsec["size"]]
    sym_by_name = {s["name"]: s for s in parsed["symbols"]}
    sym_idx_by_name = {s["name"]: i for i, s in enumerate(parsed["symbols"])}

    fn_entries = []
    for sp in fn_specs:
        s = sym_by_name[sp["sym_name"]]
        fn_entries.append((s, sym_idx_by_name[sp["sym_name"]], sp))
    by_sym_idx = {si: fi for fi, (_, si, _) in enumerate(fn_entries)}

    relocs_by_fn = [{} for _ in fn_specs]
    if rela_sec is not None:
        rb = elf_bytes[rela_sec["offset"]:rela_sec["offset"] + rela_sec["size"]]
        for i in range(0, len(rb), 24):
            r_off, r_info, _ = struct.unpack_from("<QQq", rb, i)
            r_sym = r_info >> 32
            for fi, (s, _, _) in enumerate(fn_entries):
                if s["value"] <= r_off < s["value"] + s["size"]:
                    relocs_by_fn[fi][r_off - s["value"]] = by_sym_idx[r_sym]
                    break

    certs_buf = bytearray(16)
    fn_blobs, fn_metas = [], []
    for fi, (s, sym_i, sp) in enumerate(fn_entries):
        code = text_bytes[s["value"]:s["value"] + s["size"]]
        insns = _decode_arm64_fn_s22(code, relocs_by_fn[fi])
        prog, states, fmeta = _build_arm64_hi_fn_states22(insns, sp, fn_specs, certs_buf)
        if not sp.get("use_hi_sidecar", False):
            fmeta["use_hi"] = False
        fn_blobs.append((s, sym_i, sp, prog, states, len(relocs_by_fn[fi])))
        fn_metas.append(fmeta)

    n_fns = len(fn_specs)
    tbl_off = 32
    bundle = bytearray(tbl_off + n_fns * 64)
    struct.pack_into("<8I", bundle, 0, n_fns, tsec["idx"], sym_sec["idx"],
                     rela_sec["idx"] if rela_sec is not None else 0, tbl_off, 0, 0, 0)
    for fi, (s, sym_i, sp, prog, states, n_calls) in enumerate(fn_blobs):
        name_b = sp["sym_name"].encode("ascii")
        n_off = _append_aligned(bundle, name_b)
        p_off = _append_aligned(bundle, prog)
        s_off = _append_aligned(bundle, states)
        desc = bytearray(64)
        struct.pack_into(
            "<16I", desc, 0,
            sym_i, n_off, len(name_b), s["value"], s["size"],
            p_off, len(prog), s_off, len(states),
            sp["n_args"], 0, sp["clobber_mask"], n_calls, 0, 0, 0,
        )
        bundle[tbl_off + fi * 64:tbl_off + (fi + 1) * 64] = desc

    t_tbl_off = 16
    tbuf = bytearray(t_tbl_off + n_fns * 64)
    hi_tbl_off = _append_aligned(tbuf, bytearray(n_fns * 4))
    struct.pack_into("<4I", tbuf, 0, TBUF16_MAGIC, n_fns, t_tbl_off, hi_tbl_off)
    t_offs = []
    for fi, (s, sym_i, sp, prog, states, _) in enumerate(fn_blobs):
        fmeta = fn_metas[fi]
        bufs = _norm_bufs19(sp.get("bufs", []))
        st_bytes = b"".join(struct.pack("<4I", pm, fp, nv, aux) for pm, fp, nv, aux in fmeta["tstates"])
        st_off = _append_aligned(tbuf, st_bytes)
        ss_off = 0
        if fmeta["use_stack"]:
            ss_bytes = b"".join(struct.pack("<4I", sv, spub, sri, spl) for sv, spub, sri, spl in fmeta["sstates"])
            ss_off = _append_aligned(tbuf, ss_bytes)
        hi_off = 0
        hst_off = 0
        if fmeta["use_hi"]:
            hst_bytes = b"".join(struct.pack("<4I", arm_cs, hrv, hpm, hri) for arm_cs, hrv, hpm, hri in fmeta["hstates"])
            hst_off = _append_aligned(tbuf, hst_bytes)
            hi_off = _append_aligned(tbuf, struct.pack("<4I", hst_off, fmeta["hi_rows_off"], 0, 0))
        struct.pack_into("<I", tbuf, hi_tbl_off + fi * 4, hi_off)
        use_r = 1 if sp.get("use_range_want", False) else 0
        wlo = sp.get("want_lo", 0) if use_r else 0
        whi = sp.get("want_hi", 0) if use_r else 0
        desc = bytearray(64)
        struct.pack_into("<8I", desc, 0, sp["init_pub_mask"], sp.get("ret_pub_req", 1),
                         len(bufs), st_off, use_r, wlo, whi, ss_off)
        for bi, (bl, ll, bp, brw) in enumerate(bufs):
            struct.pack_into("<4H", desc, 32 + bi * 8, bl, ll, bp, brw)
        tbuf[t_tbl_off + fi * 64:t_tbl_off + (fi + 1) * 64] = desc
        t_offs.append((st_off, ss_off, hi_off, hst_off))
    return bytes(bundle), bytes(certs_buf), bytes(tbuf), {
        "fn_metas": fn_metas, "fn_entries": fn_entries, "t_offs": t_offs, "hi_tbl_off": hi_tbl_off,
    }


def _build_selfhost22_subject(is_x86, tmpdir, allow_dummy_oob=False, pre_n_max=4096, elf_override=None):
    """Build Stage-22 proof + `ExpectedContract` for real compiled `selfhost_probe22`."""
    arch = "x86_64" if is_x86 else "arm64"
    if elf_override is not None:
        elf = elf_override
    else:
        out_o = os.path.join(tmpdir, f"probe22_{arch}.o")
        out_p = os.path.join(tmpdir, f"probe22_{arch}.proof")
        res = ode_audit.pack_verified(
            SUBJ22_SRC, None, out_o, out_p,
            fn_name="selfhost_probe22", target=arch, c_abi=True, verifier="both",
        )
        assert res["verdict"] == "shown" and res["contract_b32"] == EXPECTED_SUBJ22_CONTRACT, res
        with open(out_o, "rb") as f:
            elf = f.read()
    sym_pub = f"ode_{EXPECTED_SUBJ22_CONTRACT}"
    parsed = ode_audit.parse_elf64(elf)
    tsec = parsed["by_name"][".text"][0]
    fn_syms = [s["name"] for s in parsed["symbols"] if s["shndx"] == tsec["idx"] and s["size"] > 0]
    sym_helper = [nm for nm in fn_syms if nm != sym_pub][0]

    # Helper `mix_hi22(b0, b1, w1, b3)`: 4 args, pure range [0, 10000000000]
    if is_x86:
        hb0, hb1, hw1, hb3 = 2, 3, 4, 5
        h_cm = _m(0, 1, 2, 3, 4, 7, 8)
        h_pub = _m(1, 2, 3, 4)
        bh, nh, voff = 2, 3, 4
        p_cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13)
        exp_cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8)
        p_pub = _m(1, 2, 3)
    else:
        hb0, hb1, hw1, hb3 = 1, 2, 3, 4
        h_cm = _m(0, 4, 5, 6, 7, 8, 9, 12)
        h_pub = _m(0, 1, 2, 3)
        bh, nh, voff = 1, 2, 3
        p_cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13)
        exp_cm = p_cm
        p_pub = _m(0, 1, 2)
    h_pre = [
        _r_ge(_r_var(hb0), _r_const(0)), _r_le(_r_var(hb0), _r_const(255)),
        _r_ge(_r_var(hb1), _r_const(0)), _r_le(_r_var(hb1), _r_const(255)),
        _r_ge(_r_var(hw1), _r_const(0)), _r_le(_r_var(hw1), _r_const(255)),
        _r_ge(_r_var(hb3), _r_const(0)), _r_le(_r_var(hb3), _r_const(255)),
    ]
    sp_helper = {
        "sym_name": sym_helper, "n_args": 4, "clobber_mask": h_cm,
        "init_pub_mask": h_pub, "ret_pub_req": 1, "bufs": [],
        "use_range_want": True, "want_lo": 0, "want_hi": 1023,
        "pre_facts": h_pre, "use_stack_sidecar": False, "use_hi_sidecar": False,
        "and_hi_map": {}, "allow_dummy_oob": allow_dummy_oob,
    }
    def _cfg_h(insns):
        sp_helper["and_hi_map"] = {i: 255 for i, x in enumerate(insns) if x[0] == OP_AND_REG}
        return {}
    sp_helper["build_places"] = _cfg_h

    p_pre = _buf_pre_facts(bh, nh) + [
        _r_ge(_r_var(nh), _r_const(0)), _r_le(_r_var(nh), _r_const(pre_n_max)),
        _r_ge(_r_var(voff), _r_const(0)), _r_le(_r_var(voff), _r_const(64)),
    ]
    bufs = [(bh, nh, 1, 0)]
    sp_pub = {
        "sym_name": sym_pub, "n_args": 3, "clobber_mask": p_cm,
        "init_pub_mask": p_pub, "ret_pub_req": 1, "bufs": bufs,
        "use_range_want": True, "want_lo": 0, "want_hi": 268435455,
        "pre_facts": p_pre, "use_stack_sidecar": True,
        "use_cs_sidecar": is_x86 == 1, "use_hi_sidecar": is_x86 == 0,
        "allow_dummy_oob": allow_dummy_oob,
    }
    def _cfg_p(insns):
        sp_pub["ldrb_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM}
        sp_pub["ldr32_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM}
        sp_pub["ldr64_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDR_U64_MEM}
        sp_pub["and_hi_map"] = {i: 255 for i, x in enumerate(insns) if x[0] == OP_AND_REG}
        return {}
    sp_pub["build_places"] = _cfg_p

    # Order: ascending `.text` order (`h0` at fi=0, exported `selfhost_probe22` at fi=1).
    bundle, certs, tbuf, meta = build_stage22_module_bundle(elf, [sp_helper, sp_pub], is_x86)
    expect = build_expected_contract19(
        is_x86, sym_pub, 3, exp_cm, p_pub, 1, bufs, 1, 0, 268435455, [0] * 32, p_pre,
    )
    return elf, bundle, certs, tbuf, expect, meta


def _build_stage22_arm64_mutants(elf, bundle, certs, tbuf, expect, meta):
    """Build 25 targeted Stage-22 AArch64 AAPCS64 callee-save & hi-reg mutants."""
    muts = []
    fi_pub = 1
    fmeta = meta["fn_metas"][fi_pub]
    nodes, insns = fmeta["nodes"], fmeta["insns"]
    sstates, hstates = fmeta["sstates"], fmeta["hstates"]
    st_off, ss_off, hi_off, hst_off = meta["t_offs"][fi_pub]
    hi_rows_off = fmeta["hi_rows_off"]
    tbl_off = struct.unpack_from("<I", bundle, 16)[0]
    p_off = struct.unpack_from("<I", bundle, tbl_off + fi_pub * 64 + 20)[0]
    s_off = struct.unpack_from("<I", bundle, tbl_off + fi_pub * 64 + 28)[0]
    rows_off = struct.unpack_from("<I", bundle, p_off + 24)[0]

    def add_mut(name, m_elf=None, m_b=None, m_c=None, m_t=None, m_x=None):
        pf = pack_stage16_proof_container(
            bundle if m_b is None else bytes(m_b),
            certs if m_c is None else bytes(m_c),
            tbuf if m_t is None else bytes(m_t),
        )
        muts.append((name, elf if m_elf is None else bytes(m_elf), pf, expect if m_x is None else bytes(m_x), 0))

    def find_state(pred):
        for si, nd in enumerate(nodes):
            if pred(si, nd, insns[nd["pc"]]):
                return si
        raise AssertionError("no matching state found in arm64 selfhost_probe22")

    # 1-4. Sidecar & entry-state header attacks
    mt = bytearray(tbuf); struct.pack_into("<I", mt, 12, 0)
    add_mut("a64_hi_tbl_missing", m_t=mt)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off, 1)
    add_mut("a64_hi_entry_cs_nonzero", m_t=mt)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + 4, 1)
    add_mut("a64_hi_entry_rv_nonzero", m_t=mt)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + 8, 1)
    add_mut("a64_hi_entry_pm_nonzero", m_t=mt)

    # 5-8. Callee-save prologue & write-before-save attacks
    si_save19 = find_state(lambda si, nd, ins: ins[0] == OP_STACK_STR and ins[1] == 19)
    succ_save19 = nodes[si_save19]["succ0"]
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_save19 * 64 + 60, 0)
    add_mut("a64_cs_save_zero_sp_delta", m_b=mb)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + succ_save19 * 16, hstates[succ_save19][0] ^ 1)
    add_mut("a64_cs_save_missing_saved_bit", m_t=mt)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + succ_save19 * 16, hstates[succ_save19][0] | (1 << 10))
    add_mut("a64_cs_save_sets_dirty_bit", m_t=mt)

    si_w19 = find_state(lambda si, nd, ins: ins[0] == 2 and ins[1] == 19)
    succ_w19 = nodes[si_w19]["succ0"]
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + si_w19 * 16, hstates[si_w19][0] & ~1)
    add_mut("a64_write_x19_before_save", m_t=mt)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + succ_w19 * 16, hstates[succ_w19][0] & ~(1 << 10))
    add_mut("a64_write_x19_hides_dirty_bit", m_t=mt)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + succ_w19 * 16 + 8, hstates[succ_w19][2] ^ 1)
    add_mut("a64_write_x19_wrong_hi_pm", m_t=mt)

    # 9-12. Callee-save restore, add-sp, and ret attacks
    si_rest19 = find_state(lambda si, nd, ins: ins[0] == OP_STACK_LDR and ins[1] == 19 and ((hstates[si][0] >> 10) & 1) == 1)
    succ_rest19 = nodes[si_rest19]["succ0"]
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + succ_rest19 * 16, hstates[succ_rest19][0] | (1 << 10))
    add_mut("a64_restore_x19_keeps_dirty", m_t=mt)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + succ_rest19 * 16 + 4, hstates[succ_rest19][1] | 1)
    add_mut("a64_restore_x19_keeps_hi_rv", m_t=mt)

    si_addsp = find_state(lambda si, nd, ins: ins[0] == 15 and si > si_w19)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + si_addsp * 16, (1 << 20) | 1 | (1 << 10))
    add_mut("a64_add_sp_with_dirty_x19", m_t=mt)
    si_ret = find_state(lambda si, nd, ins: ins[0] == 12 and si > si_w19)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + si_ret * 16, 1)
    add_mut("a64_ret_with_cs_nonzero", m_t=mt)

    # 13-16. Local stack slot protection & disjointness attacks
    si_lstr = find_state(lambda si, nd, ins: ins[0] == OP_STACK_STR and ins[1] < 16)
    succ_lstr = nodes[si_lstr]["succ0"]
    k_lstr = insns[nodes[si_lstr]["pc"]][3]
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_lstr * 64 + 60, (k_lstr * 8 << 16) | 1)
    add_mut("a64_local_str_oob_sp_delta", m_b=mb)
    # Claim slot k_lstr is protected by setting saved bit (k_lstr - 1) -> canonical slot 1 + (k_lstr - 1) == k_lstr!
    mt = bytearray(tbuf); struct.pack_into("<I", mt, hst_off + si_lstr * 16, hstates[si_lstr][0] | (1 << (k_lstr - 1)))
    add_mut("a64_local_str_clobbers_cs_slot", m_t=mt)
    si_lldr = find_state(lambda si, nd, ins: ins[0] == OP_STACK_LDR and ins[1] < 16)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, ss_off + si_lldr * 16, 0)
    add_mut("a64_local_ldr_empty_slot", m_t=mt)
    mb = bytearray(bundle)
    srb_lstr = s_off + rows_off + (sstates[succ_lstr][2] + k_lstr) * 512
    mb[srb_lstr] ^= 1
    add_mut("a64_local_str_row_tamper", m_b=mb)

    # 17-20. Hi-reg preservation across `bl`, hi-reg ldrb bounds, hi-reg ALU overflow & result
    si_bl = find_state(lambda si, nd, ins: ins[0] == 18)
    succ_bl = nodes[si_bl]["succ0"]
    mb = bytearray(bundle)
    mb[s_off + hi_rows_off + (hstates[succ_bl][3] + 0) * 512] ^= 1
    add_mut("a64_hi_x19_corrupted_across_bl", m_b=mb)

    si_hi_dst = find_state(lambda si, nd, ins: ins[0] == 3 and ins[1] == 19)
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_hi_dst * 64 + 36, 0)
    add_mut("a64_hi_dst_add_bad_overflow_cert", m_b=mb)

    si_add_hi = find_state(lambda si, nd, ins: ins[0] == 3 and ins[2] >= 19)
    succ_add_hi = nodes[si_add_hi]["succ0"]
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_add_hi * 64 + 36, 0)
    add_mut("a64_hi_add_bad_overflow_cert", m_b=mb)
    mb = bytearray(bundle)
    mb[s_off + rows_off + (nodes[succ_add_hi]["reg_row"] + insns[nodes[si_add_hi]["pc"]][1]) * 512] ^= 1
    add_mut("a64_hi_add_wrong_dst_row", m_b=mb)

    # 21-24. Wide left shift (`lsl #20`, sh > 15), code tamper, contract tightening
    si_shl = find_state(lambda si, nd, ins: ins[0] == OP_SHL_IMM and ins[3] > 15)
    succ_shl = nodes[si_shl]["succ0"]
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_shl * 64 + 36, 0)
    add_mut("a64_wide_shl20_bad_overflow_cert", m_b=mb)
    mb = bytearray(bundle)
    dst_shl = insns[nodes[si_shl]["pc"]][1]
    mb[s_off + rows_off + (nodes[succ_shl]["reg_row"] + dst_shl) * 512] ^= 1
    add_mut("a64_wide_shl20_wrong_dst_row", m_b=mb)

    parsed = ode_audit.parse_elf64(elf)
    tsec = parsed["by_name"][".text"][0]
    me = bytearray(elf); me[tsec["offset"] + 88] ^= 1
    add_mut("a64_probe22_tamper_text", m_elf=me)

    mx = bytearray(expect); struct.pack_into("<I", mx, 36, 1)
    add_mut("a64_probe22_too_tight_want_hi", m_x=mx)

    # 25-28. End-to-end patched-machine-code AArch64 AAPCS64 attack ELF64s (all other edges valid!)
    fn_pub = [s for s in parsed["symbols"] if s["shndx"] == tsec["idx"] and s["size"] > 0 and s["name"].startswith("ode_")][0]
    pub_base = tsec["offset"] + fn_pub["value"]
    pub_words = [struct.unpack_from("<I", elf, pub_base + wi * 4)[0] for wi in range(fn_pub["size"] // 4)]
    nop_w = 0xD503201F

    def add_e2e_elf_mut(name, patch_fn):
        me = bytearray(elf)
        patch_fn(me, pub_base, pub_words)
        ee, bb, cc, tt, xx, _ = _build_selfhost22_subject(0, "", allow_dummy_oob=True, elf_override=bytes(me))
        muts.append((name, ee, pack_stage16_proof_container(bb, cc, tt), xx, 0))

    def _patch_clobber_cs_slot(me, base, words):
        # Redirect local spill `str/ldr x12, [sp, #32]` (slot 4) into `x19`'s saved slot `[sp, #8]` (slot 1)!
        for wi, w in enumerate(words):
            if (w >> 22) in (996, 997) and ((w >> 5) & 31) == 31 and (w & 31) < 16:
                nw = (w & ~(0xFFF << 10)) | (1 << 10)
                struct.pack_into("<I", me, base + wi * 4, nw)

    def _patch_omit_restore_x19(me, base, words):
        # Replace final `ldr x19, [sp, #8]` before `add sp` with `nop`, leaving `x19` dirty at epilogue!
        idxs = [wi for wi, w in enumerate(words) if (w >> 22) == 997 and ((w >> 5) & 31) == 31 and (w & 31) == 19]
        struct.pack_into("<I", me, base + idxs[-1] * 4, nop_w)

    def _patch_write_x19_before_save(me, base, words):
        # Omit prologue `str x19, [sp, #8]` and all epilogue `ldr x19, [sp, #8]` while still writing `x19`!
        for wi, w in enumerate(words):
            if (w >> 22) in (996, 997) and ((w >> 5) & 31) == 31 and (w & 31) == 19:
                struct.pack_into("<I", me, base + wi * 4, nop_w)

    def _patch_cs_save_overflows_sp(me, base, words):
        # Shrink `sub/add sp, sp, #48` -> `#16` so `str x20, [sp, #16]` overflows the allocated frame!
        for wi, w in enumerate(words):
            if (w & 0xFFC00FFF) in (0xD10003FF, 0x910003FF):
                nw = (w & ~(0xFFF << 10)) | (16 << 10)
                struct.pack_into("<I", me, base + wi * 4, nw)

    add_e2e_elf_mut("a64_e2e_local_str_clobbers_cs_slot", _patch_clobber_cs_slot)
    add_e2e_elf_mut("a64_e2e_omit_restore_x19", _patch_omit_restore_x19)
    add_e2e_elf_mut("a64_e2e_write_x19_before_save", _patch_write_x19_before_save)
    add_e2e_elf_mut("a64_e2e_cs_save_overflows_sp", _patch_cs_save_overflows_sp)
    return muts


def _run_selfhost22_native_oracle(elf_bytes, sym_name, tmpdir):
    """Execute audited `selfhost_probe22.o` directly on host silicon (x86-64 & Apple Silicon MAP_JIT)."""
    parsed = ode_audit.parse_elf64(elf_bytes)
    tsec = parsed["by_name"][".text"][0]
    code = bytearray(elf_bytes[tsec["offset"]:tsec["offset"] + tsec["size"]])
    sym_by_name = {s["name"]: s for s in parsed["symbols"]}
    fn_off = sym_by_name[sym_name]["value"]
    # Patch local BL / CALL relocations inside `.text` for standalone execution
    rela_sec = parsed["by_name"].get(".rela.text", [None])[0]
    if rela_sec is not None:
        rb = elf_bytes[rela_sec["offset"]:rela_sec["offset"] + rela_sec["size"]]
        for i in range(0, len(rb), 24):
            r_off, r_info, r_add = struct.unpack_from("<QQq", rb, i)
            r_sym, r_type = r_info >> 32, r_info & 0xFFFFFFFF
            tgt = parsed["symbols"][r_sym]["value"]
            if r_type in (2, 4):  # R_X86_64_PC32 / PLT32
                rel = tgt + r_add - r_off
                struct.pack_into("<i", code, r_off, rel)
            elif r_type == 283:  # R_AARCH64_CALL26
                imm26 = ((tgt + r_add - r_off) >> 2) & 0x3FFFFFF
                w = struct.unpack_from("<I", code, r_off)[0]
                struct.pack_into("<I", code, r_off, (w & 0xFC000000) | imm26)
    f_code = os.path.join(tmpdir, "selfhost22_text.bin")
    c_src = os.path.join(tmpdir, "selfhost22_oracle.c")
    bin_p = os.path.join(tmpdir, "selfhost22_oracle")
    with open(f_code, "wb") as f:
        f.write(code)
    with open(c_src, "w", encoding="utf-8") as f:
        f.write(r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static void *load_exec(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen"); exit(2); }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    uint8_t *tmp = (uint8_t *)malloc((size_t)sz);
    if (fread(tmp, 1, (size_t)sz, fp) != (size_t)sz) { perror("fread"); exit(3); }
    fclose(fp);
#ifdef __APPLE__
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(4); }
    pthread_jit_write_protect_np(0);
    memcpy(m, tmp, (size_t)sz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(m, (size_t)sz);
#else
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(4); }
    memcpy(m, tmp, (size_t)sz);
    if (mprotect(m, 65536, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(5); }
#endif
    free(tmp);
    return m;
}
static uint32_t rd32(const uint8_t *p) { uint32_t v = 0; memcpy(&v, p, 4); return v; }
static uint64_t rd64(const uint8_t *p) { uint64_t v = 0; memcpy(&v, p, 8); return v; }
typedef uint64_t (*fn_t)(const uint8_t *, uint64_t, uint64_t);
int main(int argc, char **argv) {
    uint8_t *m = (uint8_t *)load_exec(argv[1]);
    fn_t fn = (fn_t)(m + strtoull(argv[2], NULL, 10));
    uint8_t hdr[128];
    uint64_t ns[4] = {0, 31, 32, 64};
    uint64_t offs[4] = {0, 4, 8, 12};
    int n_checked = 0;
    for (int ni = 0; ni < 4; ni++) {
        for (int oi = 0; oi < 4; oi++) {
            for (int mode = 0; mode < 6; mode++) {
                uint64_t n = ns[ni], off = offs[oi];
                for (int i = 0; i < 128; i++) hdr[i] = (uint8_t)((i * 29 + mode * 17 + 7) & 0xFF);
                if (mode == 0) { memset(hdr + off, 0, 4); }
                if (mode == 1) { hdr[0] = 200; hdr[1] = 200; }
                if (mode == 2) { hdr[0] = 10; hdr[1] = 20; hdr[2] = 255; }
                if (mode == 3) { hdr[0] = 140; hdr[1] = 150; hdr[3] = 5; }
                uint64_t got = fn(hdr, n, off);
                uint64_t want = 0;
                if (n < 32 || off > 8) want = 0;
                else if ((uint64_t)hdr[0] + (uint64_t)hdr[1] > 300) want = 2;
                else {
                    uint64_t a = hdr[0], b = hdr[1], c = rd32(hdr + off + 4) & 255ULL, d = hdr[3];
                    uint64_t mix = (a + b < c + d) ? (a + b + d) : (c + d + a);
                    want = mix + ((uint64_t)hdr[2] << 20) + (rd64(hdr + 16) & 255ULL)
                         + (hdr[2] + hdr[4]) + (hdr[0] + hdr[4] + 3)
                         + (hdr[1] + hdr[4] + 5) + (hdr[3] + hdr[4] + 7);
                }
                if (got != want) {
                    fprintf(stderr, "MISMATCH n=%llu off=%llu mode=%d got=%llu want=%llu\n",
                            (unsigned long long)n, (unsigned long long)off, mode,
                            (unsigned long long)got, (unsigned long long)want);
                    return 1;
                }
                n_checked++;
            }
        }
    }
    printf("SELFHOST22_NATIVE_ORACLE_OK %d/%d\n", n_checked, n_checked);
    return 0;
}
""")
    subprocess.run(["cc", "-O2", c_src, "-o", bin_p], check=True)
    r = subprocess.run([bin_p, f_code, str(fn_off)], capture_output=True, text=True, check=True)
    assert "SELFHOST22_NATIVE_ORACLE_OK 96/96" in r.stdout, r.stdout + r.stderr
    return r.stdout.strip()


def _pack_stage22_arch(args):
    src_path, arch, out_o, out_proof = args
    prebuilt = os.environ.get("ODE_STAGE22_PREBUILT_DIR")
    if prebuilt:
        cand_o = os.path.join(prebuilt, f"s22_{arch}.o")
        cand_p = os.path.join(prebuilt, f"s22_{arch}.proof")
        cand_b = os.path.join(prebuilt, f"s22_{arch}.src.b3")
        with open(src_path, "rb") as f:
            want_b3 = ode_canon.blake3_b32(f.read())
        if os.path.isfile(cand_o) and os.path.isfile(cand_p) and os.path.isfile(cand_b):
            with open(cand_b, "r", encoding="ascii") as fb3:
                have_b3 = fb3.read().strip()
            if have_b3 == want_b3:
                shutil.copy2(cand_o, out_o)
                shutil.copy2(cand_p, out_proof)
                res = ode_audit.audit_binary(out_o, out_proof, verifier="both")
                return arch, out_o, res
    env_old = {k: os.environ.get(k) for k in ("ODE_PROVE_MAX_ASKS", "ODE_PROVE_MAX_WORK", "ODE_PROVE_MAX_SOLVER_WORK")}
    os.environ.setdefault("ODE_PROVE_MAX_ASKS", "20000")
    os.environ.setdefault("ODE_PROVE_MAX_WORK", "0")
    os.environ.setdefault("ODE_PROVE_MAX_SOLVER_WORK", "0")
    try:
        res = ode_audit.pack_verified(
            src_path, None, out_o, out_proof,
            fn_name="v_verify_selfhost22_elf64",
            target=arch, c_abi=True, verifier="both",
            stores=[VER, TASKS, os.path.join(ROOT, "std")],
        )
    finally:
        for k, v in env_old.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
    return arch, out_o, res


class TestVerifierStage22(unittest.TestCase):
    def test_stage22_dual_isa_pack_100pct_dual_self_decode_and_native_audit(self):
        with tempfile.TemporaryDirectory() as td:
            # 1. Verify BOTH x86_64 and arm64 Stage-22 binaries with odeverify + verify2
            jobs = [
                (STAGE22_SRC, arch, os.path.join(td, f"s22_{arch}.o"), os.path.join(td, f"s22_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            if os.environ.get("ODE_STAGE22_PREBUILT_DIR"):
                results = [_pack_stage22_arch(j) for j in jobs]
            else:
                with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
                    results = list(ex.map(_pack_stage22_arch, jobs))
            outs, cids = {}, {}
            for arch, out_o, res in results:
                self.assertEqual(res["verdict"], "shown", f"Stage 22 {arch} failed: {res}")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"], f"odeverify failed {arch}")
                self.assertTrue(res["verifiers"]["verify2"]["ok"], f"verify2 failed {arch}")
                self.assertEqual(res["contract_b32"], EXPECTED_STAGE22_CONTRACT)
                self.assertTrue(os.path.isfile(out_o))
                outs[arch] = out_o
                cids[arch] = res["contract_b32"]
            self.assertEqual(cids["x86_64"], cids["arm64"])

            # 2. 100.00% dual-ISA self-decoding audit of Stage 22's OWN x86-64 AND arm64 binaries!
            ok_x, tot_x, insns_x, miss_x = _scan_x86_elf_decode21(outs["x86_64"])
            self.assertEqual(miss_x, [], f"Stage 22 x86-64 self-decode misses: {miss_x[:10]}")
            self.assertEqual(ok_x, tot_x)
            self.assertGreaterEqual(tot_x, 380)
            self.assertGreaterEqual(insns_x, 60000)
            print(f"STAGE22_X86_SELF_DECODE_OK {ok_x}/{tot_x} fns ({insns_x}/{insns_x} insns, 100.00%)")

            ok_a, tot_a, words_a, miss_a = _scan_arm64_elf_decode22(outs["arm64"])
            self.assertEqual(miss_a, [], f"Stage 22 arm64 self-decode misses: {miss_a[:10]}")
            self.assertEqual(ok_a, tot_a)
            self.assertGreaterEqual(tot_a, 380)
            self.assertGreaterEqual(words_a, 75000)
            print(f"STAGE22_ARM64_SELF_DECODE_OK {ok_a}/{tot_a} fns ({words_a}/{words_a} words, 100.00%)")

            host_arch = "x86_64" if IS_LINUX_X86 else ("arm64" if IS_MAC_ARM else None)
            if host_arch is None:
                self.skipTest("host platform is neither Linux x86-64 nor macOS arm64")

            # 3. Build positive dual-ISA ELF64 cases + 24+ targeted AAPCS64 callee-save/hi-reg mutants
            cases = []
            host_subj_elf, host_subj_sym = None, None
            for is_x86 in (1, 0):
                tag = "x86" if is_x86 else "a64"
                elf, b, c, t, x, meta = _build_selfhost22_subject(is_x86, td)
                pf = pack_stage16_proof_container(b, c, t)
                cases.append((f"pos_selfhost22_{tag}", elf, pf, x, 1))
                if (is_x86 == 1 and IS_LINUX_X86) or (is_x86 == 0 and IS_MAC_ARM):
                    host_subj_elf = elf
                    host_subj_sym = f"ode_{EXPECTED_SUBJ22_CONTRACT}"
                if is_x86 == 0:
                    cases.extend(_build_stage22_arm64_mutants(elf, b, c, t, x, meta))
                else:
                    parsed = ode_audit.parse_elf64(elf)
                    tsec = parsed["by_name"][".text"][0]
                    me = bytearray(elf); me[tsec["offset"] + 8] ^= 1
                    cases.append(("x86_probe22_tamper_text", bytes(me), pf, x, 0))
                # Stage 21 / 20 / 19 regressions (delegation + coexistence)
                e21, b21, c21, t21, x21, _ = _build_selfhost21_subject(is_x86, td)
                cases.append((f"pos_reg21_{tag}", e21, pack_stage16_proof_container(b21, c21, t21), x21, 1))
                e20, b20, c20, t20, x20, _ = _build_stack_disp_subject(is_x86, td)
                cases.append((f"pos_reg20_stack_{tag}", e20, pack_stage16_proof_container(b20, c20, t20), x20, 1))
                eh, bh, ch, th, xh, _ = _build_hash_eq_ct_subject(is_x86, td)
                cases.append((f"pos_reg19_ct_{tag}", eh, pack_stage16_proof_container(bh, ch, th), xh, 1))
                ea, ba, ca, ta, xa, _ = _build_adler32_subject(is_x86, td)
                cases.append((f"pos_reg20_adler32_{tag}", ea, pack_stage16_proof_container(ba, ca, ta), xa, 1))

            # 4. Run compiled native `v_verify_selfhost22_elf64` on ALL positive & mutant cases!
            _run_native_cases(outs[host_arch], f"ode_{EXPECTED_STAGE22_CONTRACT}", cases, td)
            n_pos = sum(1 for *_, w in cases if w == 1)
            n_mut = sum(1 for *_, w in cases if w == 0)
            print(f"STAGE22_NATIVE_AUDIT_OK host={host_arch} pos={n_pos} muts_refused={n_mut} total={len(cases)}")

            # 5. Execute the audited `selfhost_probe22.o` natively on host silicon!
            oracle = _run_selfhost22_native_oracle(host_subj_elf, host_subj_sym, td)
            print(oracle)


if __name__ == "__main__":
    unittest.main()







