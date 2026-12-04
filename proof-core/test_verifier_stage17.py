#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 17 (`verifier_stage17.ode`).

Stage 17 (`v_verify_selfhost_elf64`) composes Stage 16 (`s16`), Stage 14 (`s14`),
and Stage 8 (`s8`) by BLAKE3 digest and adds:
  1. `OP_LDR_U32_MEM` (op = 24): 32-bit buffer loads (`ldr wD, [xN, #0]` on
     AArch64; `mov r32, [r64]` on x86-64) with exact 4-byte in-bounds proof
     `[addr, addr + 4) <= [base, base + len)`, in-trace address check,
     `[0, 2^32 - 1]` range bounds, and `buf_pub` trace propagation.
  2. Sound buffer-passing and range-mode `OP_CALL` (op = 18): lifts Stage 16's
     zero-buffer / exact-only callee restriction by discharging every callee
     buffer descriptor `(c_bl, c_ll, c_bp)` via substituted Farkas interval
     containment `[c_base, c_base + c_len) <= [p_base, p_base + p_len)`,
     `c_len >= 0`, and `c_bp <= p_bp`, plus callee preconditions and range
     return `[c_wlo, c_whi]` bounds.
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
import odec

from test_verifier_stage9 import (
    _build_farkas_cert, _enc_row95,
    _r_const, _r_var, _r_add, _r_sub, _r_neg,
)
from test_verifier_stage13 import (
    _append_aligned, _jcc_guard_rows, _r_ge, _r_le, _run_native_cases,
)
from test_verifier_stage14 import (
    X86_HW_TO_R16, _build_call16_cert, _build_place16_cert, _build_subst_item,
    _compile_multi_elf, _decode_arm64_fn_s14, _m,
)
from test_verifier_stage16 import (
    IS_LINUX_X86, IS_MAC_ARM,
    OP_LDRB_MEM, OP_AND_REG, OP_AND_IMM, OP_SHR_IMM, OP_LEA_ADD,
    pack_stage16_proof_container, build_expected_contract16,
    _x86_ilen16, _pub_set_bit, _cert_le_const, _cert_ge_const,
    _cert_ldrb_bounds, _compile_single_elf, _buf_pre_facts, _patch_u32,
    _build_ct_bytes_eq_subject, _build_hl_mem_sum_subject,
    _build_multi_fn_ct_subject,
)

STAGE17_SRC = os.path.join(VER, "verifier_stage17.ode")
EXPECTED_STAGE17_CONTRACT = "uainx4qoolizomu4xofjvxvrsmsdjzlpnjqdbhuyzup5upbkvoaq"

OP_LDR_U32_MEM = 24
TBUF16_MAGIC = 909199444


def _entry_reg_valid(n_args, is_x86):
    if is_x86 == 0:
        return (1 << n_args) - 1
    return ((1 << n_args) - 1) << 1


def _x86_reg_idx(hw):
    r = X86_HW_TO_R16.get(hw, 16)
    assert r < 16, f"x86 hw reg {hw} not handled"
    return r


def _pack_stage17_arch(args):
    src_path, arch, obj, prf = args
    cache_dir = os.environ.get("ODE_STAGE17_PREBUILT_DIR")
    if cache_dir:
        tag = "x86_64" if arch == "x86_64" else "arm64"
        co = os.path.join(cache_dir, f"s17_{tag}.o")
        cp = os.path.join(cache_dir, f"s17_{tag}.o.proof")
        cd = os.path.join(cache_dir, f"s17_{tag}.src.b3")
        with open(src_path, "rb") as sf:
            src_b3 = ode_canon.blake3_b32(sf.read())
        if os.path.isfile(co) and os.path.isfile(cp) and os.path.isfile(cd):
            with open(cd, "r", encoding="utf-8") as df:
                cached_b3 = df.read().strip()
            if cached_b3 == src_b3:
                shutil.copy2(co, obj)
                shutil.copy2(cp, prf)
                res = ode_audit.audit_binary(
                    obj, proof_path=prf, expect_contract=EXPECTED_STAGE17_CONTRACT, verifier="both",
                )
                return arch, obj, res

    tool = os.path.join(LANG, "ode_tool.py")
    cmd = [
        sys.executable, tool, "pack", src_path,
        "--fn", "v_verify_selfhost_elf64",
        "--target", arch, "--c-abi",
        "--verifier", "both",
        "--store", VER, "--store", TASKS, "--store", os.path.join(ROOT, "std"),
        "--out", obj, "--proof", prf,
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"Stage 17 pack failed on {arch} (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_STAGE17_CONTRACT, verifier="both",
    )
    return arch, obj, res


def _decode_arm64_fn_s17(code, fn_off, rela_map, sym_to_fi):
    """Decode an AArch64 function body into Stage-17 (op, a, b, imm) records."""
    assert len(code) % 4 == 0
    insns = []
    n_calls = 0
    for wi in range(len(code) // 4):
        w = struct.unpack_from("<I", code, wi * 4)[0]
        if (w >> 10) == 3035136:  # ldr wD, [xAddr, 0] (0xB9400000)
            insns.extend([(OP_LDR_U32_MEM, w & 31, (w >> 5) & 31, 0), (13, 0, 0, 0)])
        elif (w >> 10) == 937984:  # ldrb wD, [xAddr, 0]
            insns.extend([(OP_LDRB_MEM, w & 31, (w >> 5) & 31, 0), (13, 0, 0, 0)])
        elif (w >> 21) == 1104 and ((w >> 10) & 63) == 0:
            rd, rn, rm = w & 31, (w >> 5) & 31, (w >> 16) & 31
            insns.extend([(2, rd, rn, 0), (OP_AND_REG, rd, rm, 0)])
        elif (w >> 22) == 845 and ((w >> 10) & 63) == 63:
            rd, rn, sh = w & 31, (w >> 5) & 31, (w >> 16) & 63
            insns.extend([(2, rd, rn, 0), (OP_SHR_IMM, rd, 0, sh)])
        elif (w >> 10) == 2396167:
            rd, rn = w & 31, (w >> 5) & 31
            insns.extend([(2, rd, rn, 0), (OP_AND_IMM, rd, 0, 255)])
        else:
            one_ins, one_c = _decode_arm64_fn_s14(code[wi * 4:(wi + 1) * 4], fn_off + wi * 4, rela_map, sym_to_fi)
            for op, a, b, imm in one_ins:
                if op in (10, 11):
                    imm = 2 * wi + imm
                insns.append((op, a, b, imm))
            n_calls += one_c
    return insns, n_calls


def _x86_ilen17(code, pc):
    n = len(code)
    if pc >= n:
        return 0
    try:
        l16 = _x86_ilen16(code, pc)
    except AssertionError:
        l16 = 0
    if l16 != 0:
        return l16
    b0 = code[pc]
    if b0 == 0x8B and pc + 2 <= n:
        m = code[pc + 1]
        if m < 64 and (m & 7) not in (4, 5):
            return 2
    if 0x40 <= b0 <= 0x47 and pc + 3 <= n and code[pc + 1] == 0x8B:
        m = code[pc + 2]
        if m < 64 and (m & 7) not in (4, 5):
            return 3
    return 0


def _decode_x86_fn_s17(code, fn_off, rela_map, sym_to_fi):
    """Decode an x86-64 function body into Stage-17 (op, a, b, imm) records."""
    pc = 0
    offs, lens = [], []
    while pc < len(code):
        l = _x86_ilen17(code, pc)
        assert 1 <= l <= len(code) - pc, f"x86 decode failed/truncated at pc={pc} l={l} rem={len(code) - pc}"
        offs.append(pc)
        lens.append(l)
        pc += l
    off_to_idx = {o: i for i, o in enumerate(offs)}
    jcc8_map = {0x72: 0, 0x73: 1, 0x76: 2, 0x77: 3, 0x74: 4, 0x75: 5}
    jcc32_map = {0x82: 0, 0x83: 1, 0x86: 2, 0x87: 3, 0x84: 4, 0x85: 5}
    rr_map = {0x89: 2, 0x01: 3, 0x29: 5, 0x39: 8, 0x21: OP_AND_REG}
    insns = []
    n_calls = 0
    for idx, (pc, l) in enumerate(zip(offs, lens)):
        b0 = code[pc]
        if l == 2 and b0 == 0x8B:
            m = code[pc + 1]
            insns.append((OP_LDR_U32_MEM, _x86_reg_idx((m >> 3) & 7), _x86_reg_idx(m & 7), 0))
        elif l == 3 and 0x40 <= b0 <= 0x47 and code[pc + 1] == 0x8B:
            m = code[pc + 2]
            rd = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7))
            rs = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            insns.append((OP_LDR_U32_MEM, rd, rs, 0))
        elif l == 1 and b0 == 0xC3:
            insns.append((12, 0, 0, 0))
        elif l == 1 and b0 == 0x90:
            insns.append((13, 0, 0, 0))
        elif l == 2 and b0 == 0xEB:
            rel = struct.unpack_from("<b", code, pc + 1)[0]
            insns.append((11, 0, 0, off_to_idx[pc + 2 + rel]))
        elif l == 2 and b0 in jcc8_map:
            rel = struct.unpack_from("<b", code, pc + 1)[0]
            insns.append((10, jcc8_map[b0], 0, off_to_idx[pc + 2 + rel]))
        elif l == 5 and b0 == 0xE9:
            rel = struct.unpack_from("<i", code, pc + 1)[0]
            insns.append((11, 0, 0, off_to_idx[pc + 5 + rel]))
        elif l == 6 and b0 == 0x0F and code[pc + 1] in jcc32_map:
            rel = struct.unpack_from("<i", code, pc + 2)[0]
            insns.append((10, jcc32_map[code[pc + 1]], 0, off_to_idx[pc + 6 + rel]))
        elif l == 5 and b0 == 0xE8:
            rel_ent = rela_map[fn_off + pc + 1]
            sym_idx = rel_ent[0]
            insns.append((18, 0, 0, sym_to_fi[sym_idx]))
            n_calls += 1
        elif l == 3 and b0 == 0x0F and code[pc + 1] == 0xB6:
            m = code[pc + 2]
            insns.append((OP_LDRB_MEM, _x86_reg_idx((m >> 3) & 7), _x86_reg_idx(m & 7), 0))
        elif l == 4 and 0x40 <= b0 <= 0x4F and code[pc + 1] == 0x0F and code[pc + 2] == 0xB6:
            m = code[pc + 3]
            rd = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7))
            rs = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            insns.append((OP_LDRB_MEM, rd, rs, 0))
        elif l == 4 and 0x48 <= b0 <= 0x4F and code[pc + 1] == 0x8D:
            m, sib = code[pc + 2], code[pc + 3]
            rd = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7))
            rb = _x86_reg_idx(((b0 & 1) << 3) | (sib & 7))
            ri = _x86_reg_idx((((b0 >> 1) & 1) << 3) | ((sib >> 3) & 7))
            insns.append((OP_LEA_ADD, rd, rb, ri))
        elif l == 3 and b0 in (0x48, 0x49, 0x4C, 0x4D) and code[pc + 1] in rr_map:
            m = code[pc + 2]
            dst = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            src = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7))
            insns.append((rr_map[code[pc + 1]], dst, src, 0))
        elif l == 4 and b0 in (0x48, 0x49) and code[pc + 1] == 0x83:
            m = code[pc + 2]
            sub_op = (m >> 3) & 7
            hw = ((b0 & 1) << 3) | (m & 7)
            imm = code[pc + 3]
            if hw == 4 and sub_op == 5:
                insns.append((14, 0, 0, imm))
            elif hw == 4 and sub_op == 0:
                insns.append((15, 0, 0, imm))
            else:
                op_map = {0: 4, 5: 6, 7: 9}
                insns.append((op_map[sub_op], _x86_reg_idx(hw), 0, imm))
        elif l == 4 and b0 in (0x48, 0x49) and code[pc + 1] == 0xC1:
            m = code[pc + 2]
            dst = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            insns.append((OP_SHR_IMM, dst, 0, code[pc + 3]))
        elif l == 6 and b0 == 0x48 and code[pc + 1] == 0x05:
            insns.append((4, 0, 0, struct.unpack_from("<I", code, pc + 2)[0]))
        elif l == 6 and b0 == 0x48 and code[pc + 1] == 0x25:
            insns.append((OP_AND_IMM, 0, 0, struct.unpack_from("<I", code, pc + 2)[0]))
        elif l == 7 and b0 in (0x48, 0x49) and code[pc + 1] == 0xC7:
            m = code[pc + 2]
            dst = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            insns.append((1, dst, 0, struct.unpack_from("<I", code, pc + 3)[0]))
        elif l == 7 and b0 in (0x48, 0x49) and code[pc + 1] == 0x81:
            m = code[pc + 2]
            sub_op = (m >> 3) & 7
            dst = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            imm = struct.unpack_from("<I", code, pc + 3)[0]
            if sub_op == 4:
                insns.append((OP_AND_IMM, dst, 0, imm))
            else:
                op_map = {0: 4, 5: 6, 7: 9}
                insns.append((op_map[sub_op], dst, 0, imm))
        else:
            raise AssertionError(f"Unhandled x86 insn pc={pc} l={l} bytes={code[pc:pc+l].hex(' ')}")
    return insns, n_calls


def _cert_ldr32_bounds(facts, addr_row, base_row, len_row, certs_buf, allow_dummy_oob=False):
    """Build Stage-17 4-byte in-bounds proof `[addr, addr + 4) <= [base, base + len)`."""
    g0 = _r_sub(base_row, addr_row)
    g0[0] -= 1
    try:
        c0 = _append_aligned(certs_buf, _build_farkas_cert(facts, g0))
    except AssertionError:
        if not allow_dummy_oob:
            raise
        c0 = _append_aligned(certs_buf, _build_farkas_cert(facts, _r_const(-1)))
    mid = _r_sub(addr_row, base_row)
    g1 = _r_sub(mid, len_row)
    g1[0] += 3
    try:
        g1_cert = _build_farkas_cert(facts, g1)
    except AssertionError:
        if not allow_dummy_oob:
            raise
        g1_cert = _build_farkas_cert(facts, _r_const(-1))
    c1 = _append_aligned(certs_buf, _enc_row95(mid) + g1_cert)
    return c0, c1


def _build_call_bufs17_cert(regs, init_regs, facts, p_bufs, c_bufs, p_map, certs_buf, allow_dummy_oob=False):
    """Build `c_nb * 32`-byte buffer-containment cert table for `v_call_bufs17`."""
    entries = []
    for j, (c_bl, c_ll, _c_bp) in enumerate(c_bufs):
        p_bi = p_map[j]
        p_bl, p_ll, _p_bp = p_bufs[p_bi]
        c_base = regs[c_bl - 1]
        c_len = regs[c_ll - 1]
        p_base = init_regs[p_bl - 1]
        p_len = init_regs[p_ll - 1]
        g_len = _r_neg(c_len); g_len[0] -= 1
        g_lo = _r_sub(p_base, c_base); g_lo[0] -= 1
        mid0 = _r_add(c_base, c_len)
        mid1 = _r_add(p_base, p_len)
        g_hi = _r_sub(mid0, mid1); g_hi[0] -= 1
        def _fc(g):
            try:
                return _append_aligned(certs_buf, _build_farkas_cert(facts, g))
            except AssertionError:
                if not allow_dummy_oob:
                    raise
                return _append_aligned(certs_buf, _build_farkas_cert(facts, _r_const(-1)))
        o_len = _fc(g_len)
        o_lo = _fc(g_lo)
        o_mid0 = _append_aligned(certs_buf, _enc_row95(mid0))
        o_mid1 = _append_aligned(certs_buf, _enc_row95(mid1))
        o_hi = _fc(g_hi)
        entries.append(struct.pack("<IIIIIIII", p_bi, o_len, o_lo, o_mid0, o_mid1, o_hi, 0, 0))
    return _append_aligned(certs_buf, b"".join(entries))


def _build_call_range_cert(regs, facts, cspec, is_x86, certs_buf, allow_dummy_oob=False):
    """Build Stage-14/17 `CallCert` (24 B) for range-mode `OP_CALL` (subst + pre items)."""
    cn_args = cspec["n_args"]
    c_nvars = cn_args + is_x86
    subst_vecs = {}
    subst_bytes = bytearray()
    if is_x86 == 0:
        for k in range(1, cn_args + 1):
            subst_vecs[k] = list(regs[k - 1])
            subst_bytes.extend(_enc_row95(subst_vecs[k]))
    else:
        subst_vecs[1] = _r_var(1)
        subst_bytes.extend(_enc_row95(subst_vecs[1]))
        for k in range(2, cn_args + 2):
            subst_vecs[k] = list(regs[k - 1])
            subst_bytes.extend(_enc_row95(subst_vecs[k]))
    subst_off = _append_aligned(certs_buf, subst_bytes)

    pre_items_bytes = bytearray()
    for p_vec in cspec.get("pre_facts", []):
        psub_off, pout_off, pout_vec, _ = _build_subst_item(p_vec, subst_vecs, c_nvars, certs_buf)
        g = _r_neg(pout_vec); g[0] -= 1
        try:
            c_off = _append_aligned(certs_buf, _build_farkas_cert(facts, g))
        except AssertionError:
            if not allow_dummy_oob:
                raise
            c_off = _append_aligned(certs_buf, _build_farkas_cert(facts, _r_const(-1)))
        pre_items_bytes.extend(struct.pack("<3I", psub_off, pout_off, c_off))
    pres_off = _append_aligned(certs_buf, bytes(pre_items_bytes)) if pre_items_bytes else 0
    return _append_aligned(certs_buf, struct.pack("<6I", c_nvars, subst_off, 0, 0, pres_off, 0))


def _build_fn_prog_states17(insns, fn_spec, all_specs, is_x86, certs_buf):
    """Build Stage-17 `(prog_bytes, states_bytes, tstates_list)` for one function."""
    n_args = fn_spec["n_args"]
    pre_facts = fn_spec.get("pre_facts", [])
    want = fn_spec.get("want", [0] * 32)
    use_range = fn_spec.get("use_range_want", 0)
    wlo = fn_spec.get("want_lo", 0)
    whi = fn_spec.get("want_hi", 0)
    bufs = fn_spec.get("bufs", [])
    init_pub_mask = fn_spec["init_pub_mask"]
    places = fn_spec.get("places", {})
    ldrb_buf_idx = fn_spec.get("ldrb_buf_idx", {})
    ldr32_buf_idx = fn_spec.get("ldr32_buf_idx", {})
    call_buf_map = fn_spec.get("call_buf_map", {})
    and_hi_map = fn_spec.get("and_hi_map", {})
    shr_hi_map = fn_spec.get("shr_hi_map", {})
    allow_dummy_oob = fn_spec.get("allow_dummy_oob", False)

    row_pool = [[0] * 32]
    def alloc_rows(rows):
        idx = len(row_pool)
        for r in rows:
            row_pool.append(list(r))
        return idx

    init_regs = [_r_var(k + 1) for k in range(16)]

    nodes, tstates, visited_places, work = [], [], {}, []

    def add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                 is_pl=0, pl_off=0, meas_row=0, reg_row=None, fact_row=None):
        rr = alloc_rows(regs) if reg_row is None else reg_row
        frow = alloc_rows(facts) if (fact_row is None and facts) else (fact_row or 0)
        si = len(nodes)
        nodes.append({
            "pc": pc, "n_facts": len(facts), "reg_row": rr, "flags_row": fr,
            "fact_row": frow, "flags_valid": fv, "succ0": 0xFFFFFFFF, "succ1": 0xFFFFFFFF,
            "cert0": 0, "cert1": 0, "is_place": is_pl, "place_off": pl_off,
            "meas_row": meas_row, "frame_id": fid, "reg_valid": rv, "frame_mask": fm,
            "_regs": regs, "_facts": facts, "_pm": pm, "_fp": fp, "_nv": nv,
        })
        tstates.append([pm, fp, nv, 0])
        return si

    def step_to(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=None, fact_row=None):
        if pc in places:
            spec_p = places[pc]
            p_nv = spec_p["n_vars"]
            hi = visited_places.get(pc)
            is_back = hi is not None
            arr_si = add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, is_pl=1, reg_row=reg_row, fact_row=fact_row)
            if not is_back:
                h_regs = spec_p["head_regs"]
                h_rv = spec_p["head_rv"]
                h_pm = spec_p["head_pm"]
                p_invs = spec_p["invs"]
                p_meas = spec_p.get("meas_row", None)
                h_m_row = alloc_rows([p_meas]) if p_meas is not None else 0
                hi = add_node(pc, h_regs, p_invs, 0, 0, 0, h_rv, fm, h_pm, 0, max(16, p_nv), meas_row=h_m_row)
                nodes[hi]["frame_id"] = hi
                visited_places[pc] = hi
                work.append(hi)
            hi_nd = nodes[hi]
            nodes[arr_si]["succ0"] = hi
            h_nv = max(16, p_nv)
            s_rows = spec_p["subst_fn"](regs, facts)
            sub_map = {k: (s_rows[k - 1] if k <= len(s_rows) else _r_var(k)) for k in range(1, h_nv + 1)}
            nodes[arr_si]["place_off"] = _build_place16_cert(
                regs, facts, hi_nd["_regs"], hi_nd["_facts"],
                spec_p.get("meas_row", None), hi_nd["reg_valid"],
                h_nv, sub_map, is_back, certs_buf,
            )
            return arr_si
        si = add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=reg_row, fact_row=fact_row)
        work.append(si)
        return si

    def expand(si, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, rr, frow):
        nd = nodes[si]
        pc = nd["pc"]
        op, a, b, imm = insns[pc]
        if op == 13:
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=rr, fact_row=frow)
        elif op == 12:
            if use_range == 0:
                g0 = _r_sub(regs[0], want); g0[0] -= 1
                g1 = _r_sub(want, regs[0]); g1[0] -= 1
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g0))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g1))
            else:
                nd["cert0"] = _cert_ge_const(facts, regs[0], wlo, certs_buf)
                nd["cert1"] = _cert_le_const(facts, regs[0], whi, certs_buf)
        elif op in (1, 2, 3, 4, 5, 6):
            nregs = [list(r) for r in regs]
            if op == 1:
                nregs[a] = _r_const(imm); npb = 1
            elif op == 2:
                nregs[a] = list(regs[b]); npb = (pm >> b) & 1
            elif op == 3:
                nregs[a] = _r_add(regs[a], regs[b]); npb = ((pm >> a) & 1) & ((pm >> b) & 1)
            elif op == 4:
                nregs[a] = _r_add(regs[a], _r_const(imm)); npb = (pm >> a) & 1
            elif op == 5:
                nregs[a] = _r_sub(regs[a], regs[b]); npb = ((pm >> a) & 1) & ((pm >> b) & 1)
            else:
                nregs[a] = _r_sub(regs[a], _r_const(imm)); npb = (pm >> a) & 1
            if op in (3, 4, 5, 6):
                g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
                g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            nrv = rv | (1 << a)
            npm = _pub_set_bit(pm, a, npb)
            nfv = fv if (is_x86 == 0 or op in (1, 2)) else 0
            nd["succ0"] = step_to(pc + 1, nregs, facts, nfv, fr if nfv else 0, fid, nrv, fm, npm, fp if nfv else 0, nv, fact_row=frow)
        elif op in (8, 9):
            fa = list(regs[a])
            fb = list(regs[b]) if op == 8 else _r_const(imm)
            nfr = alloc_rows([fa, fb])
            nfp = (((pm >> a) & 1) & ((pm >> b) & 1)) if op == 8 else ((pm >> a) & 1)
            nd["succ0"] = step_to(pc + 1, regs, facts, 1, nfr, fid, rv, fm, pm, nfp, nv, reg_row=rr, fact_row=frow)
        elif op == 11:
            nd["succ0"] = step_to(imm, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=rr, fact_row=frow)
        elif op == 10:
            fa, fb = row_pool[fr], row_pool[fr + 1]
            for side, tgt_pc, s_key, c_key in ((0, imm, "succ0", "cert0"), (1, pc + 1, "succ1", "cert1")):
                g_rows, _ = _jcc_guard_rows(a, fa, fb, side)
                nd[s_key] = step_to(
                    tgt_pc, regs, facts + g_rows, fv, fr, fid, rv, fm, pm, fp, nv,
                    reg_row=rr, fact_row=(frow if not g_rows else None),
                )
                nd[c_key] = 0
        elif op == 14:
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, imm << 16, pm, fp if nfv else 0, nv, reg_row=rr, fact_row=frow)
        elif op == 15:
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, 0, pm, fp if nfv else 0, nv, reg_row=rr, fact_row=frow)
        elif op in (16, 17):
            nfm = ((fm >> 16) << 16) | (imm << 4) | 1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, nfm, pm, fp, nv, reg_row=rr, fact_row=frow)
        elif op == 18:  # CALL (exact OR range-mode, WITH OR WITHOUT buffers!)
            cspec = all_specs[imm]
            c_bufs = cspec.get("bufs", [])
            if c_bufs:
                p_map = call_buf_map[pc]
                tstates[si][3] = _build_call_bufs17_cert(
                    regs, init_regs, facts, bufs, c_bufs, p_map, certs_buf,
                    allow_dummy_oob=allow_dummy_oob,
                )
            c_cm = cspec["clobber_mask"]
            nrv = (rv & ~c_cm) | 1
            npm = pm & ~c_cm
            if cspec["ret_pub_req"]:
                npm |= 1
            nfm = (((fm >> 16) << 16) | (((fm >> 4) & 0xFFF) << 4) | 2) if is_x86 == 0 else fm
            if cspec.get("use_range_want", 0) == 0:
                co, ret_vec, _ = _build_call16_cert(regs, facts, cspec, is_x86, certs_buf)
                nd["place_off"] = co
                nregs = [list(r) for r in regs]
                nregs[0] = ret_vec
                nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, nrv, nfm, npm, 0, nv, fact_row=frow)
            else:
                nd["place_off"] = _build_call_range_cert(regs, facts, cspec, is_x86, certs_buf, allow_dummy_oob=False)
                v_new = nv + 1
                nregs = [list(r) for r in regs]
                nregs[0] = _r_var(v_new)
                nfacts = facts + [
                    _r_ge(_r_var(v_new), _r_const(cspec["want_lo"])),
                    _r_le(_r_var(v_new), _r_const(cspec["want_hi"])),
                ]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, nrv, nfm, npm, 0, v_new)
        elif op in (OP_LDRB_MEM, OP_LDR_U32_MEM):
            bi = ldrb_buf_idx[pc] if op == OP_LDRB_MEM else ldr32_buf_idx[pc]
            bl, ll, bp = bufs[bi]
            tstates[si][3] = bi
            if op == OP_LDRB_MEM:
                c0, c1 = _cert_ldrb_bounds(facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], certs_buf, allow_dummy_oob=allow_dummy_oob)
                hi_v = 255
            else:
                c0, c1 = _cert_ldr32_bounds(facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], certs_buf, allow_dummy_oob=allow_dummy_oob)
                hi_v = 4294967295
            nd["cert0"], nd["cert1"] = c0, c1
            v_new = nv + 1
            nregs = [list(r) for r in regs]
            nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi_v))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, bp), 0, v_new)
        elif op == OP_AND_REG:
            hi_default = regs[b][0] if all(v == 0 for v in regs[b][1:]) else 255
            hi = and_hi_map.get(pc, hi_default)
            tstates[si][3] = hi
            nd["cert0"] = _cert_ge_const(facts, regs[b], 0, certs_buf)
            nd["cert1"] = _cert_le_const(facts, regs[b], hi, certs_buf)
            v_new = nv + 1
            nregs = [list(r) for r in regs]
            nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi))]
            npb = ((pm >> a) & 1) & ((pm >> b) & 1)
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, _pub_set_bit(pm, a, npb), 0, v_new)
        elif op == OP_AND_IMM:
            tstates[si][3] = imm
            v_new = nv + 1
            nregs = [list(r) for r in regs]
            nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(imm))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new)
        elif op == OP_SHR_IMM:
            hi = shr_hi_map[pc]
            tstates[si][3] = hi
            nd["cert0"] = _cert_ge_const(facts, regs[a], 0, certs_buf)
            nd["cert1"] = _cert_le_const(facts, regs[a], hi, certs_buf)
            v_new = nv + 1
            nregs = [list(r) for r in regs]
            nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi >> imm))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new)
        elif op == OP_LEA_ADD:
            nregs = [list(r) for r in regs]
            nregs[a] = _r_add(regs[b], regs[imm])
            g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
            g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            npb = ((pm >> b) & 1) & ((pm >> imm) & 1)
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), fp, nv, fact_row=frow)
        else:
            raise AssertionError(f"Unexpected op {op} at pc={pc}")

    init_rv = _entry_reg_valid(n_args, is_x86)
    step_to(0, init_regs, list(pre_facts), 0, 0, 0, init_rv, 0, init_pub_mask, 0, 16)
    while work:
        wsi = work.pop(0)
        wnd = nodes[wsi]
        expand(wsi, wnd["_regs"], wnd["_facts"], wnd["flags_valid"], wnd["flags_row"],
               wnd["frame_id"], wnd["reg_valid"], wnd["frame_mask"],
               wnd["_pm"], wnd["_fp"], wnd["_nv"], wnd["reg_row"], wnd["fact_row"])

    n_insns, n_states, n_pre = len(insns), len(nodes), len(pre_facts)
    rows_off = n_states * 64
    want_off = 32 + n_insns * 16
    pre_off = want_off + 512
    prog_buf = bytearray(struct.pack("<IIIIIIII", n_insns, n_args, n_pre, n_states, want_off, pre_off, rows_off, 0))
    for op, a, b, imm in insns:
        prog_buf += struct.pack("<IIII", op, a, b, imm)
    prog_buf += _enc_row95(want)
    for pf in pre_facts:
        prog_buf += _enc_row95(pf)

    states_buf = bytearray()
    for nd in nodes:
        states_buf += struct.pack(
            "<IIIIIIIIIIIIIIII",
            nd["pc"], nd["n_facts"], nd["reg_row"], nd["flags_row"],
            nd["fact_row"], nd["flags_valid"], nd["succ0"], nd["succ1"],
            nd["cert0"], nd["cert1"], nd["is_place"], nd["place_off"],
            nd["meas_row"], nd["frame_id"], nd["reg_valid"], nd["frame_mask"],
        )
    for r in row_pool:
        states_buf += _enc_row95(r)
    return bytes(prog_buf), bytes(states_buf), tstates, {"nodes": nodes, "tstates": tstates, "insns": insns}


def build_stage17_module_bundle(elf_bytes, fn_specs, is_x86):
    """Build Stage-17 `(bundle_bytes, certs_bytes, tbuf_bytes, meta)` for an ELF64 `.o`."""
    parsed = ode_audit.parse_elf64(elf_bytes)
    text_sec = parsed["by_name"][".text"][0]
    text_data = elf_bytes[text_sec["offset"]:text_sec["offset"] + text_sec["size"]]
    text_shndx = text_sec["idx"]
    symtab_shndx = parsed["by_name"][".symtab"][0]["idx"]
    rela_secs = parsed["by_name"].get(".rela.text") or []
    rela_shndx = rela_secs[0]["idx"] if rela_secs else 0

    rela_map = {}
    if rela_secs:
        rsec = rela_secs[0]
        rdata = elf_bytes[rsec["offset"]:rsec["offset"] + rsec["size"]]
        for off in range(0, len(rdata), 24):
            r_off, r_info, r_add = struct.unpack_from("<QQq", rdata, off)
            rela_map[r_off] = (r_info >> 32, r_info & 0xFFFFFFFF, r_add)

    sym_by_name = {}
    for idx, sym in enumerate(parsed["symbols"]):
        if sym["name"]:
            sym_by_name[sym["name"]] = (idx, sym)
    sym_to_fi = {sym_by_name[sp["sym_name"]][0]: fi for fi, sp in enumerate(fn_specs)}

    certs_buf = bytearray(16)
    fn_entries, fn_metas = [], []
    for fi, sp in enumerate(fn_specs):
        sym_idx, sym = sym_by_name[sp["sym_name"]]
        fn_off, fn_sz = sym["value"], sym["size"]
        fn_code = text_data[fn_off:fn_off + fn_sz]
        insns, n_calls = (
            _decode_x86_fn_s17(fn_code, fn_off, rela_map, sym_to_fi)
            if is_x86 else
            _decode_arm64_fn_s17(fn_code, fn_off, rela_map, sym_to_fi)
        )
        sp["_insns"] = insns
        if "build_places" in sp:
            sp["places"] = sp["build_places"](insns)
        prog_b, states_b, tstates, fmeta = _build_fn_prog_states17(insns, sp, fn_specs, is_x86, certs_buf)
        fn_entries.append((sp, sym_idx, fn_off, fn_sz, n_calls, prog_b, states_b, tstates))
        fn_metas.append(fmeta)

    n_fns = len(fn_entries)
    tbl_off = 32
    bundle = bytearray(tbl_off + n_fns * 64)
    struct.pack_into("<8I", bundle, 0, n_fns, text_shndx, symtab_shndx, rela_shndx, tbl_off, 0, 0, 0)
    for fi, (sp, sym_idx, fn_off, fn_sz, n_calls, prog_b, states_b, _) in enumerate(fn_entries):
        nb = sp["sym_name"].encode("ascii")
        n_off = _append_aligned(bundle, nb)
        p_off = _append_aligned(bundle, prog_b)
        s_off = _append_aligned(bundle, states_b)
        struct.pack_into(
            "<16I", bundle, tbl_off + fi * 64,
            sym_idx, n_off, len(nb), fn_off, fn_sz,
            p_off, len(prog_b), s_off, len(states_b),
            sp["n_args"], 0, sp["clobber_mask"], n_calls, 0, 0, 0,
        )

    t_tbl = 16
    t_cur = t_tbl + n_fns * 64
    t_blob = bytearray()
    tbuf = bytearray(t_cur)
    struct.pack_into("<4I", tbuf, 0, TBUF16_MAGIC, n_fns, t_tbl, 0)
    for fi, (sp, _, _, _, _, _, _, tstates) in enumerate(fn_entries):
        st_off = t_cur + len(t_blob)
        for pm, fp, nv, aux in tstates:
            t_blob.extend(struct.pack("<4I", pm, fp, nv, aux))
        bufs = sp.get("bufs") or []
        struct.pack_into(
            "<8I", tbuf, t_tbl + fi * 64,
            sp["init_pub_mask"], sp["ret_pub_req"], len(bufs), st_off,
            1 if sp.get("use_range_want") else 0, sp.get("want_lo", 0), sp.get("want_hi", 0), 0,
        )
        for bi, (bl, ll, bp) in enumerate(bufs):
            struct.pack_into("<4H", tbuf, t_tbl + fi * 64 + 32 + bi * 8, bl, ll, bp, 0)
    tbuf.extend(t_blob)
    return bytes(bundle), bytes(certs_buf), bytes(tbuf), {"fn_metas": fn_metas, "fn_entries": fn_entries}


# ---------------------------------------------------------------------------
# Real Compiled Dual-ISA Stage-17 Subjects (Self-Audit + Buffer-Passing CALL)
# ---------------------------------------------------------------------------
U32_ALL_ZERO_SRC = """def u32_zero_from(b, i, n) {
    if i + 4 > n then 1
    else if b[i] + b[i + 1] * 256 + b[i + 2] * 65536 + b[i + 3] * 16777216 != 0 then 0
    else u32_zero_from(b, i + 4, n)
}
fn v_u32_all_zero(buf: n bytes, n: number) -> u64
    requires n <= 256
    returns u32_zero_from(buf, 0, n) below 2
    trace depends on buf, n
{
    var i: u64 := 0
    while i + 4 <= n
        maintains i <= n
        decreases n - i
    {
        if buf.u32(i) != 0 { return 0 }
        i += 4
    }
    return 1
}
"""

U32_LAST_OK_SRC = """fn u32_last_ok(buf: n bytes, n: number) -> u64
    requires n >= 4, n <= 256
    returns (buf[n - 4] + buf[n - 3] * 256 + buf[n - 2] * 65536 + buf[n - 1] * 16777216) % 256 below 256
    trace depends on n
{
    let w: u64 := buf.u32(n - 4)
    return w & 255
}
"""

U32_OOB_SRC = """fn u32_oob_read(buf: n bytes, n: number) -> u64
    requires n >= 4, n <= 256
    returns 0 below 256
    trace depends on n
{
    let w: u64 := buf.u32(n - 3)
    return w & 255
}
"""

SLICE_CT_MODULE_SRC = """def bytes_neq_from(a, b, i, n) {
    if i >= n then 0
    else if a[i] != b[i] then 1
    else bytes_neq_from(a, b, i + 1, n)
}
fn ct_slice_neq(a: n bytes, b: n bytes, n: number) -> u64
    requires n <= 64
    returns bytes_neq_from(a, b, 0, n) below 2
    trace depends on n
{
    var acc: u64 := 0
    var i: u64 := 0
    while i < n
        maintains i <= n, acc <= i
        decreases n - i
    {
        let xa: u64 := a[i]
        let xb: u64 := b[i]
        let d0: u64 := (xa + 120) + 120
        let d: u64 := (d0 + 16) - xb
        let dm: u64 := d & 255
        let nz: u64 := ((dm + 120) + 120 + 15) >> 8
        acc := acc + nz
        i := i + 1
    }
    return ((acc + 120) + 120 + 15) >> 8
}
fn caller_slice_ct(a: n bytes, b: n bytes, n: number, off: number, m: number) -> u64
    requires n <= 64, off <= n, m <= n - off
    returns bytes_neq_from(a[off .. off + m], b[off .. off + m], 0, m) below 2
    trace depends on n, off, m
{
    let r: u64 := ct_slice_neq(a + off, b + off, m)
    return r
}
"""

EXACT_BUF_CALL_SRC = """fn buf_peek_len(buf: n bytes, n: number) -> u64
    requires n >= 4, n <= 64
    returns n
    trace depends on n
{
    let _w: u64 := buf.u32(0)
    return n
}
fn caller_exact_buf(buf: n bytes, n: number, off: number, m: number) -> u64
    requires n <= 64, off <= n, m >= 4, m <= n - off
    returns m + 1
    trace depends on n, off, m
{
    let r: u64 := buf_peek_len(buf + off, m)
    return r + 1
}
"""

RANGE_LO1_CALL_SRC = """fn buf_tag_lo1(buf: n bytes, n: number) -> u64
    requires n >= 4, n <= 64
    returns 1 + (buf[0] % 256) below 257
    trace depends on n
{
    let w: u64 := buf.u32(0)
    return (w & 255) + 1
}
fn caller_range_lo1(buf: n bytes, n: number, off: number, m: number) -> u64
    requires n <= 64, off <= n, m >= 4, m <= n - off
    returns 1 + (buf[off] % 256) below 257
    trace depends on n, off, m
{
    let r: u64 := buf_tag_lo1(buf + off, m)
    return r
}
"""


def _build_u32_all_zero_subject(is_x86, tmpdir):
    """Real compiled `v_u32_all_zero(buf, n)` using `OP_LDR_U32_MEM`."""
    p = os.path.join(tmpdir, f"u32_zero_{is_x86}.ode")
    with open(p, "w", encoding="utf-8") as f:
        f.write(U32_ALL_ZERO_SRC)
    elf = _compile_single_elf(p, "v_u32_all_zero", is_x86)
    bl, ll = (2, 3) if is_x86 else (1, 2)
    pre = _buf_pre_facts(bl, ll) + [_r_ge(_r_var(ll), _r_const(0)), _r_le(_r_var(ll), _r_const(256))]
    r_i = 6 if is_x86 else 8
    v_i = 4 if is_x86 else 3
    head_pc = 1 if is_x86 else 2
    ldr_pc = 6 if is_x86 else 10
    head_regs = [[0] * 32 for _ in range(16)]
    head_regs[bl - 1] = _r_var(bl)
    head_regs[ll - 1] = _r_var(ll)
    head_regs[r_i] = _r_var(v_i)
    h_invs = pre + [_r_ge(_r_var(v_i), _r_const(0)), _r_le(_r_var(v_i), _r_var(ll))]
    meas = _r_sub(_r_var(ll), _r_var(v_i))
    def _subst(regs, _facts):
        out = [_r_var(k) for k in range(1, 17)]
        out[v_i - 1] = list(regs[r_i])
        return out
    pub = _m(bl - 1, ll - 1)
    fn_spec = {
        "sym_name": "v_u32_all_zero",
        "n_args": 2,
        "clobber_mask": _m(0, 6, 7, 8) if is_x86 else _m(0, 8, 12, 13),
        "init_pub_mask": pub,
        "ret_pub_req": 1,
        "bufs": [(bl, ll, 1)],
        "use_range_want": True,
        "want_lo": 0,
        "want_hi": 1,
        "pre_facts": pre,
        "ldr32_buf_idx": {ldr_pc: 0},
        "places": {
            head_pc: {
                "n_vars": v_i, "head_regs": head_regs,
                "head_rv": _m(bl - 1, ll - 1, r_i),
                "head_pm": _m(bl - 1, ll - 1, r_i),
                "invs": h_invs, "meas_row": meas, "subst_fn": _subst,
            },
        },
    }
    b, c, t, meta = build_stage17_module_bundle(elf, [fn_spec], is_x86)
    proof = pack_stage16_proof_container(b, c, t)
    expect = build_expected_contract16(
        is_x86, "v_u32_all_zero", 2, fn_spec["clobber_mask"], pub, 1,
        [(bl, ll, 1)], 1, 0, 1, None, pre,
    )
    return elf, proof, expect, (b, c, t, meta)


def _build_u32_oob_pair(is_x86, tmpdir):
    """Paired real-compiled `u32_last_ok` (`buf.u32(n-4)`) vs `u32_oob_read` (`buf.u32(n-3)`)."""
    bl, ll = (2, 3) if is_x86 else (1, 2)
    pre = _buf_pre_facts(bl, ll) + [_r_ge(_r_var(ll), _r_const(4)), _r_le(_r_var(ll), _r_const(256))]
    pub = _m(bl - 1, ll - 1)
    out = {}
    for tag, src, fn_nm, dummy in (
        ("ok", U32_LAST_OK_SRC, "u32_last_ok", False),
        ("oob", U32_OOB_SRC, "u32_oob_read", True),
    ):
        p = os.path.join(tmpdir, f"u32_{tag}_{is_x86}.ode")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src)
        elf = _compile_single_elf(p, fn_nm, is_x86)
        cm = _m(0, 6, 7) if is_x86 else _m(0, 8, 12, 13)
        fn_spec = {
            "sym_name": fn_nm, "n_args": 2, "clobber_mask": cm,
            "init_pub_mask": pub, "ret_pub_req": 0, "bufs": [(bl, ll, 0)],
            "use_range_want": True, "want_lo": 0, "want_hi": 255,
            "pre_facts": pre, "allow_dummy_oob": dummy,
        }
        def _mk_places(insns, _sp=fn_spec):
            ldr_pc = [i for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM][0]
            _sp["ldr32_buf_idx"] = {ldr_pc: 0}
            return {}
        fn_spec["build_places"] = _mk_places
        if tag == "oob":
            fn_spec["allow_dummy_oob"] = False
            with unittest.TestCase().assertRaises(AssertionError):
                build_stage17_module_bundle(elf, [fn_spec], is_x86)
            fn_spec["allow_dummy_oob"] = True
        b, c, t, meta = build_stage17_module_bundle(elf, [fn_spec], is_x86)
        proof = pack_stage16_proof_container(b, c, t)
        expect = build_expected_contract16(
            is_x86, fn_nm, 2, cm, pub, 0, [(bl, ll, 0)],
            1, 0, 255, None, pre,
        )
        out[tag] = (elf, proof, expect, (b, c, t, meta))
    return out["ok"], out["oob"]


def _build_slice_ct_module_subject(is_x86, tmpdir, *, oob_slice=False, launder_bp=False, no_parent_bufs=False, callee_hi=1):
    """Real compiled 2-fn buffer-passing CT module: `caller_slice_ct` -> `ct_slice_neq`."""
    arch = "x86_64" if is_x86 else "arm64"
    elf, syms = _compile_multi_elf(
        SLICE_CT_MODULE_SRC, ["ct_slice_neq", "caller_slice_ct"], "caller_slice_ct", arch, tmpdir,
    )
    c_sym, p_sym = syms[0], syms[1]
    ca, cb, cn = (2, 3, 4) if is_x86 else (1, 2, 3)
    c_pre = (
        _buf_pre_facts(ca, cn) + _buf_pre_facts(cb, cn)
        + [_r_ge(_r_var(cn), _r_const(0)), _r_le(_r_var(cn), _r_const(64))]
    )
    c_bp = 1 if launder_bp else 0
    c_pub = _m(ca - 1, cb - 1, cn - 1)
    def _c_places(insns):
        ldr_pcs = [i for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM]
        shr_pcs = [i for i, x in enumerate(insns) if x[0] == OP_SHR_IMM]
        jcc_pcs = [i for i, x in enumerate(insns) if x[0] == 10]
        cmp_pc = [i for i, x in enumerate(insns) if x[0] == 8 and i < jcc_pcs[0]][-1]
        r_i = insns[cmp_pc][1]
        init_zeros = [x[1] for x in insns[:cmp_pc] if x[0] == 1 and x[3] == 0]
        r_acc = [r for r in init_zeros if r != r_i][0]
        v_acc, v_i = cn + 1, cn + 2
        h_regs = [[0] * 32 for _ in range(16)]
        h_regs[ca - 1] = _r_var(ca); h_regs[cb - 1] = _r_var(cb); h_regs[cn - 1] = _r_var(cn)
        h_regs[r_acc] = _r_var(v_acc); h_regs[r_i] = _r_var(v_i)
        h_invs = c_pre + [
            _r_ge(_r_var(v_i), _r_const(0)), _r_le(_r_var(v_i), _r_var(cn)),
            _r_ge(_r_var(v_acc), _r_const(0)), _r_le(_r_var(v_acc), _r_var(v_i)),
        ]
        def _sub(regs, _facts):
            out = [_r_var(k) for k in range(1, 17)]
            out[v_acc - 1] = list(regs[r_acc]); out[v_i - 1] = list(regs[r_i])
            return out
        c_spec["ldrb_buf_idx"] = {ldr_pcs[0]: 0, ldr_pcs[1]: 1}
        c_spec["shr_hi_map"] = {shr_pcs[0]: 510, shr_pcs[1]: 319}
        return {
            cmp_pc: {
                "n_vars": v_i, "head_regs": h_regs,
                "head_rv": _m(ca - 1, cb - 1, cn - 1, r_acc, r_i),
                "head_pm": c_pub | _m(r_i),
                "invs": h_invs, "meas_row": _r_sub(_r_var(cn), _r_var(v_i)), "subst_fn": _sub,
            },
        }
    c_cm = _m(0, 4, 5, 6, 7, 8) if is_x86 else _m(0, 7, 8, 9, 10, 11, 12, 13, 14)
    c_spec = {
        "sym_name": c_sym, "n_args": 3, "clobber_mask": c_cm,
        "init_pub_mask": c_pub, "ret_pub_req": 0,
        "bufs": [(ca, cn, c_bp), (cb, cn, c_bp)],
        "use_range_want": True, "want_lo": 0, "want_hi": callee_hi,
        "pre_facts": c_pre, "build_places": _c_places,
    }
    pa, pb, pn, poff, pm_v = (2, 3, 4, 5, 6) if is_x86 else (1, 2, 3, 4, 5)
    # Keep m <= 64 and a+n, b+n <= 2^64-2 on oob_slice so ALL callee preconditions are genuinely proved!
    if oob_slice:
        p_pre = [
            _r_ge(_r_var(pa), _r_const(0)), _r_le(_r_add(_r_var(pa), _r_var(pn)), _r_const((1 << 64) - 2)),
            _r_ge(_r_var(pb), _r_const(0)), _r_le(_r_add(_r_var(pb), _r_var(pn)), _r_const((1 << 64) - 2)),
            _r_ge(_r_var(pn), _r_const(0)), _r_le(_r_var(pn), _r_const(64)),
            _r_ge(_r_var(poff), _r_const(0)), _r_le(_r_var(poff), _r_var(pn)),
            _r_ge(_r_var(pm_v), _r_const(0)), _r_le(_r_var(pm_v), _r_const(64)),
            _r_le(_r_add(_r_var(poff), _r_var(pm_v)), _r_add(_r_var(pn), _r_const(1))),
        ]
    else:
        p_pre = (
            _buf_pre_facts(pa, pn) + _buf_pre_facts(pb, pn)
            + [_r_ge(_r_var(pn), _r_const(0)), _r_le(_r_var(pn), _r_const(64)),
               _r_ge(_r_var(poff), _r_const(0)), _r_le(_r_var(poff), _r_var(pn)),
               _r_ge(_r_var(pm_v), _r_const(0)),
               _r_le(_r_add(_r_var(poff), _r_var(pm_v)), _r_var(pn))]
        )
    p_pub = _m(pa - 1, pb - 1, pn - 1, poff - 1, pm_v - 1)
    p_cm = c_cm | _m(pa - 1, pb - 1, pn - 1)
    p_bufs = [] if no_parent_bufs else [(pa, pn, 0), (pb, pn, 0)]
    def _p_places(insns):
        call_pc = [i for i, x in enumerate(insns) if x[0] == 18][0]
        p_spec["call_buf_map"] = {call_pc: [0, 1]}
        return {}
    p_spec = {
        "sym_name": p_sym, "n_args": 5, "clobber_mask": p_cm,
        "init_pub_mask": p_pub, "ret_pub_req": 0,
        "bufs": p_bufs, "use_range_want": True, "want_lo": 0, "want_hi": callee_hi,
        "pre_facts": p_pre, "build_places": _p_places,
        "allow_dummy_oob": oob_slice,
    }
    if oob_slice:
        p_spec["allow_dummy_oob"] = False
        with unittest.TestCase().assertRaises(AssertionError):
            build_stage17_module_bundle(elf, [c_spec, p_spec], is_x86)
        p_spec["allow_dummy_oob"] = True
    if no_parent_bufs:
        p_spec["bufs"] = [(pa, pn, 0), (pb, pn, 0)]
    b, c, t, meta = build_stage17_module_bundle(elf, [c_spec, p_spec], is_x86)
    if no_parent_bufs:
        tb = bytearray(t)
        struct.pack_into("<I", tb, 16 + 1 * 64 + 8, 0)
        tb[16 + 1 * 64 + 32:16 + 1 * 64 + 64] = b"\x00" * 32
        t = bytes(tb)
    proof = pack_stage16_proof_container(b, c, t)
    expect = build_expected_contract16(
        is_x86, p_sym, 5, p_cm, p_pub, 0, p_bufs,
        1, 0, callee_hi, None, p_pre,
    )
    return elf, proof, expect, (b, c, t, meta)


def _build_exact_buf_call_subject(is_x86, tmpdir):
    """Real compiled 2-fn buffered exact-return CALL (`c_nb=1, c_ur=0`): `caller_exact_buf` -> `buf_peek_len`."""
    arch = "x86_64" if is_x86 else "arm64"
    elf, syms = _compile_multi_elf(
        EXACT_BUF_CALL_SRC, ["buf_peek_len", "caller_exact_buf"], "caller_exact_buf", arch, tmpdir,
    )
    c_sym, p_sym = syms[0], syms[1]
    cb, cn = (2, 3) if is_x86 else (1, 2)
    c_pre = _buf_pre_facts(cb, cn) + [_r_ge(_r_var(cn), _r_const(4)), _r_le(_r_var(cn), _r_const(64))]
    c_pub = _m(cb - 1, cn - 1)
    c_cm = _m(0, 4, 5, 6, 7, 8) if is_x86 else _m(0, 7, 8, 9, 10, 11, 12, 13, 14)
    def _c_pl(insns):
        ldr_pc = [i for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM][0]
        c_spec["ldr32_buf_idx"] = {ldr_pc: 0}
        return {}
    c_spec = {
        "sym_name": c_sym, "n_args": 2, "clobber_mask": c_cm,
        "init_pub_mask": c_pub, "ret_pub_req": 1, "bufs": [(cb, cn, 0)],
        "use_range_want": False, "want": _r_var(cn), "want_row": _r_var(cn),
        "pre_facts": c_pre, "build_places": _c_pl,
    }
    pb, pn, poff, pm_v = (2, 3, 4, 5) if is_x86 else (1, 2, 3, 4)
    p_pre = _buf_pre_facts(pb, pn) + [
        _r_ge(_r_var(pn), _r_const(0)), _r_le(_r_var(pn), _r_const(64)),
        _r_ge(_r_var(poff), _r_const(0)), _r_le(_r_var(poff), _r_var(pn)),
        _r_ge(_r_var(pm_v), _r_const(4)), _r_le(_r_add(_r_var(poff), _r_var(pm_v)), _r_var(pn)),
    ]
    p_pub = _m(pb - 1, pn - 1, poff - 1, pm_v - 1)
    p_cm = c_cm | _m(pb - 1, pn - 1)
    def _p_pl(insns):
        call_pc = [i for i, x in enumerate(insns) if x[0] == 18][0]
        p_spec["call_buf_map"] = {call_pc: [0]}
        return {}
    p_want = _r_add(_r_var(pm_v), _r_const(1))
    p_spec = {
        "sym_name": p_sym, "n_args": 4, "clobber_mask": p_cm,
        "init_pub_mask": p_pub, "ret_pub_req": 1, "bufs": [(pb, pn, 0)],
        "use_range_want": False, "want": p_want, "want_row": p_want,
        "pre_facts": p_pre, "build_places": _p_pl,
    }
    b, c, t, meta = build_stage17_module_bundle(elf, [c_spec, p_spec], is_x86)
    proof = pack_stage16_proof_container(b, c, t)
    expect = build_expected_contract16(
        is_x86, p_sym, 4, p_cm, p_pub, 1, [(pb, pn, 0)], 0, 0, 0, p_want, p_pre,
    )
    return elf, proof, expect, (b, c, t, meta)


def _build_range_lo1_call_subject(is_x86, tmpdir):
    """Real compiled 2-fn buffered range-mode CALL with nonzero `want_lo = 1` (`[1, 256]`)."""
    arch = "x86_64" if is_x86 else "arm64"
    elf, syms = _compile_multi_elf(
        RANGE_LO1_CALL_SRC, ["buf_tag_lo1", "caller_range_lo1"], "caller_range_lo1", arch, tmpdir,
    )
    c_sym, p_sym = syms[0], syms[1]
    cb, cn = (2, 3) if is_x86 else (1, 2)
    c_pre = _buf_pre_facts(cb, cn) + [_r_ge(_r_var(cn), _r_const(4)), _r_le(_r_var(cn), _r_const(64))]
    c_pub = _m(cb - 1, cn - 1)
    c_cm = _m(0, 4, 5, 6, 7, 8) if is_x86 else _m(0, 7, 8, 9, 10, 11, 12, 13, 14)
    def _c_pl(insns):
        ldr_pc = [i for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM][0]
        c_spec["ldr32_buf_idx"] = {ldr_pc: 0}
        return {}
    c_spec = {
        "sym_name": c_sym, "n_args": 2, "clobber_mask": c_cm,
        "init_pub_mask": c_pub, "ret_pub_req": 0, "bufs": [(cb, cn, 0)],
        "use_range_want": True, "want_lo": 1, "want_hi": 256,
        "pre_facts": c_pre, "build_places": _c_pl,
    }
    pb, pn, poff, pm_v = (2, 3, 4, 5) if is_x86 else (1, 2, 3, 4)
    p_pre = _buf_pre_facts(pb, pn) + [
        _r_ge(_r_var(pn), _r_const(0)), _r_le(_r_var(pn), _r_const(64)),
        _r_ge(_r_var(poff), _r_const(0)), _r_le(_r_var(poff), _r_var(pn)),
        _r_ge(_r_var(pm_v), _r_const(4)), _r_le(_r_add(_r_var(poff), _r_var(pm_v)), _r_var(pn)),
    ]
    p_pub = _m(pb - 1, pn - 1, poff - 1, pm_v - 1)
    p_cm = c_cm | _m(pb - 1, pn - 1)
    def _p_pl(insns):
        call_pc = [i for i, x in enumerate(insns) if x[0] == 18][0]
        p_spec["call_buf_map"] = {call_pc: [0]}
        return {}
    p_spec = {
        "sym_name": p_sym, "n_args": 4, "clobber_mask": p_cm,
        "init_pub_mask": p_pub, "ret_pub_req": 0, "bufs": [(pb, pn, 0)],
        "use_range_want": True, "want_lo": 1, "want_hi": 256,
        "pre_facts": p_pre, "build_places": _p_pl,
    }
    b, c, t, meta = build_stage17_module_bundle(elf, [c_spec, p_spec], is_x86)
    proof = pack_stage16_proof_container(b, c, t)
    expect = build_expected_contract16(
        is_x86, p_sym, 4, p_cm, p_pub, 0, [(pb, pn, 0)], 1, 1, 256, None, p_pre,
    )
    return elf, proof, expect, (b, c, t, meta)


def _build_u32_leaky_addr_subject(is_x86, tmpdir):
    """Isolated kept-out-of-trace address on `OP_LDR_U32_MEM`: `buf` is NOT in `init_pub_mask`, `bp=0`."""
    bl, ll = (2, 3) if is_x86 else (1, 2)
    pre = _buf_pre_facts(bl, ll) + [_r_ge(_r_var(ll), _r_const(4)), _r_le(_r_var(ll), _r_const(256))]
    pub = _m(ll - 1)  # ONLY length `n` is in trace; `buf` base pointer is kept out of trace!
    p = os.path.join(tmpdir, f"u32_leaky_{is_x86}.ode")
    with open(p, "w", encoding="utf-8") as f:
        f.write(U32_LAST_OK_SRC)
    elf = _compile_single_elf(p, "u32_last_ok", is_x86)
    cm = _m(0, 6, 7) if is_x86 else _m(0, 8, 12, 13)
    fn_spec = {
        "sym_name": "u32_last_ok", "n_args": 2, "clobber_mask": cm,
        "init_pub_mask": pub, "ret_pub_req": 0, "bufs": [(bl, ll, 0)],
        "use_range_want": True, "want_lo": 0, "want_hi": 255, "pre_facts": pre,
    }
    def _mk_pl(insns):
        ldr_pc = [i for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM][0]
        fn_spec["ldr32_buf_idx"] = {ldr_pc: 0}
        return {}
    fn_spec["build_places"] = _mk_pl
    b, c, t, meta = build_stage17_module_bundle(elf, [fn_spec], is_x86)
    proof = pack_stage16_proof_container(b, c, t)
    expect = build_expected_contract16(is_x86, "u32_last_ok", 2, cm, pub, 0, [(bl, ll, 0)], 1, 0, 255, None, pre)
    return elf, proof, expect


def _state_nf(bundle, fn_idx, si):
    s_off = struct.unpack_from("<I", bundle, 32 + fn_idx * 64 + 28)[0]
    return struct.unpack_from("<I", bundle, s_off + si * 64 + 4)[0]


def _state_nv(tbuf, fn_idx, si):
    st_off_t = struct.unpack_from("<I", tbuf, 16 + fn_idx * 64 + 12)[0]
    return struct.unpack_from("<I", tbuf, st_off_t + si * 16 + 8)[0]


def _state_fact_row_off(bundle, fn_idx, si, fact_idx):
    """Exact byte offset of `fact_idx` inside state `si` of function `fn_idx` in Stage-14/17 `bundle`."""
    p_off = struct.unpack_from("<I", bundle, 32 + fn_idx * 64 + 20)[0]
    s_off = struct.unpack_from("<I", bundle, 32 + fn_idx * 64 + 28)[0]
    rows_off = struct.unpack_from("<I", bundle, p_off + 24)[0]
    f_row = struct.unpack_from("<I", bundle, s_off + si * 64 + 16)[0]
    return s_off + rows_off + (f_row + fact_idx) * 512


def _read_cell95(buf, off):
    lo, hi, sg = struct.unpack_from("<QII", buf, off)
    mag = lo | (hi << 64)
    return -mag if sg else mag


def _write_cell95(buf, off, val):
    sg = 1 if val < 0 else 0
    mag = -val if val < 0 else val
    struct.pack_into("<QII", buf, off, mag & 0xFFFFFFFFFFFFFFFF, mag >> 64, sg)


def _run_subject17_oracle(u32_zero_elf, slice_ct_elf, tmpdir):
    """Execute compiled Stage-17 subjects natively on host silicon (Linux x86-64 / macOS arm64)."""
    is_x86 = 1 if IS_LINUX_X86 else 0
    if not (IS_LINUX_X86 or IS_MAC_ARM):
        return
    u32_p = ode_audit.parse_elf64(u32_zero_elf)
    t0 = u32_p["by_name"][".text"][0]
    u32_text = u32_zero_elf[t0["offset"]:t0["offset"] + t0["size"]]
    u32_off = [s["value"] for s in u32_p["symbols"] if s["name"] == "v_u32_all_zero"][0]
    assert 0 <= u32_off < len(u32_text)

    sl_p = ode_audit.parse_elf64(slice_ct_elf)
    t1 = sl_p["by_name"][".text"][0]
    sl_text = bytearray(slice_ct_elf[t1["offset"]:t1["offset"] + t1["size"]])
    sym_vals = {idx: s["value"] for idx, s in enumerate(sl_p["symbols"])}
    caller_off = [s["value"] for s in sl_p["symbols"] if s["name"] in ("caller_slice_ct", "top")][0]
    assert 0 <= caller_off < len(sl_text)
    for rsec in sl_p["by_name"].get(".rela.text") or []:
        rd = slice_ct_elf[rsec["offset"]:rsec["offset"] + rsec["size"]]
        for o in range(0, len(rd), 24):
            ro, ri, ra = struct.unpack_from("<QQq", rd, o)
            si, rt = ri >> 32, ri & 0xFFFFFFFF
            tgt = sym_vals[si]
            if is_x86 and rt in (2, 4):  # R_X86_64_PC32 / PLT32
                disp = tgt + ra - ro
                assert -(1 << 31) <= disp < (1 << 31)
                struct.pack_into("<i", sl_text, ro, disp)
            elif (not is_x86) and rt in (282, 283):  # R_AARCH64_JUMP26 / CALL26
                delta = tgt + ra - ro
                assert (delta & 3) == 0 and -(1 << 27) <= delta < (1 << 27)
                w = struct.unpack_from("<I", sl_text, ro)[0]
                struct.pack_into("<I", sl_text, ro, (w & 0xFC000000) | ((delta >> 2) & 0x03FFFFFF))
            else:
                raise AssertionError(f"Unexpected relocation type {rt} at off={ro}")

    f0 = os.path.join(tmpdir, "u32_zero.bin")
    f1 = os.path.join(tmpdir, "slice_ct.bin")
    with open(f0, "wb") as fh:
        fh.write(u32_text)
    with open(f1, "wb") as fh:
        fh.write(bytes(sl_text))

    c_src = os.path.join(tmpdir, "oracle17.c")
    bin_p = os.path.join(tmpdir, "oracle17")
    with open(c_src, "w", encoding="utf-8") as fh:
        fh.write("""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#ifdef __APPLE__
#include <pthread.h>
#include <libkern/OSCacheControl.h>
#endif
static void *load_exec(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    if (sz <= 0 || sz > 65536) { fprintf(stderr, "bad code size %ld\\n", sz); exit(2); }
    fseek(f, 0, SEEK_SET);
    uint8_t *tmp = (uint8_t *)malloc((size_t)sz);
    if (!tmp || fread(tmp, 1, (size_t)sz, f) != (size_t)sz) exit(3);
    fclose(f);
#ifdef __APPLE__
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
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
typedef uint64_t (*fn_u32z_t)(const uint8_t *, uint64_t);
typedef uint64_t (*fn_sl_t)(const uint8_t *, const uint8_t *, uint64_t, uint64_t, uint64_t);
int main(int argc, char **argv) {
    uint8_t *m0 = (uint8_t *)load_exec(argv[1]);
    uint8_t *m1 = (uint8_t *)load_exec(argv[2]);
    fn_u32z_t f_zero = (fn_u32z_t)(m0 + strtoull(argv[3], NULL, 10));
    fn_sl_t f_slice = (fn_sl_t)(m1 + strtoull(argv[4], NULL, 10));
    uint8_t z[16] = {0};
    if (f_zero(z, 16) != 1) { fprintf(stderr, "z16 fail\\n"); return 10; }
    if (f_zero(z, 0) != 1) { fprintf(stderr, "z0 fail\\n"); return 11; }
    z[4] = 9; /* trailing partial byte at index 4 ignored for complete-word lengths 1,3,5 */
    if (f_zero(z, 1) != 1 || f_zero(z, 3) != 1 || f_zero(z, 5) != 1) { fprintf(stderr, "z partial fail\\n"); return 12; }
    if (f_zero(z, 8) != 0) { fprintf(stderr, "z8 fail\\n"); return 13; }
    z[4] = 0; z[15] = 1;
    if (f_zero(z, 16) != 0 || f_zero(z, 12) != 1) { fprintf(stderr, "z15/z12 fail\\n"); return 14; }
    uint8_t a[16] = {9,1,2,3,4,5,6,7,8,9,10,11,12,13,14,99};
    uint8_t b[16] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,77};
    if (f_slice(a, b, 16, 1, 14) != 0) { fprintf(stderr, "sl eq fail\\n"); return 15; }
    b[7] = (uint8_t)(b[7] - 1); /* negative direction mismatch */
    if (f_slice(a, b, 16, 1, 14) != 1) { fprintf(stderr, "sl neq- fail\\n"); return 16; }
    b[7] = a[7];
    b[2] = (uint8_t)(b[2] + 1); b[3] = (uint8_t)(b[3] - 1); /* cancelling diffs MUST still return 1! */
    if (f_slice(a, b, 16, 1, 14) != 1) { fprintf(stderr, "sl cancel fail\\n"); return 17; }
    if (f_slice(a, b, 16, 4, 10) != 0) { fprintf(stderr, "sl tail eq fail\\n"); return 18; }
    printf("SUBJECT17_ORACLE_OK 12/12\\n");
    return 0;
}
""")
    cc = "clang" if IS_MAC_ARM else "gcc"
    r = subprocess.run([cc, "-O2", c_src, "-o", bin_p], capture_output=True, text=True)
    assert r.returncode == 0, f"oracle cc failed: {r.stderr}"
    r2 = subprocess.run([bin_p, f0, f1, str(u32_off), str(caller_off)], capture_output=True, text=True)
    assert r2.returncode == 0 and "SUBJECT17_ORACLE_OK 12/12" in r2.stdout, f"oracle failed: {r2.stdout}\n{r2.stderr}"


class TestVerifierStage17(unittest.TestCase):
    """End-to-end dual-ISA + native-silicon causal suite for Verifier Stage 17."""

    def test_stage17_dual_verify_and_native_audit(self):
        with tempfile.TemporaryDirectory(prefix="stage17_") as td:
            pack_jobs = [
                (STAGE17_SRC, "x86_64", os.path.join(td, "s17_x86.o"), os.path.join(td, "s17_x86.proof")),
                (STAGE17_SRC, "arm64", os.path.join(td, "s17_arm.o"), os.path.join(td, "s17_arm.proof")),
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                packed = dict((a, (o, r)) for a, o, r in pool.map(_pack_stage17_arch, pack_jobs))

            for arch in ("x86_64", "arm64"):
                _, res = packed[arch]
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertEqual(res["contract_b32"], EXPECTED_STAGE17_CONTRACT)
                self.assertEqual(res["coverage"]["hooks"], 0)
                self.assertEqual(res["coverage"]["undef_symbols"], 0)
                self.assertEqual(res["coverage"]["extra_exec_sections"], 0)
            self.assertEqual(packed["x86_64"][1]["symbol"], packed["arm64"][1]["symbol"])

            if not (IS_LINUX_X86 or IS_MAC_ARM):
                self.skipTest("Native Stage-17 binary execution requires Linux x86-64 or macOS arm64")

            host_obj = packed["x86_64"][0] if IS_LINUX_X86 else packed["arm64"][0]
            host_is_x86 = 1 if IS_LINUX_X86 else 0

            cases = []  # (label, elf, proof, expect, expected_rc)
            host_u32_elf = None
            host_slice_elf = None

            for is_x86, tag in ((0, "arm64"), (1, "x86_64")):
                # 1. Real compiled `v_u32_all_zero` (verifier kernel `OP_LDR_U32_MEM` loop)
                elf_z, prf_z, exp_z, (bz, cz, tz, mz) = _build_u32_all_zero_subject(is_x86, td)
                cases.append((f"pos_u32_all_zero_{tag}", elf_z, prf_z, exp_z, 1))
                if is_x86 == host_is_x86:
                    host_u32_elf = elf_z

                # 1b. Isolated kept-out-of-trace address on `OP_LDR_U32_MEM` (`buf` not in `init_pub_mask`) -> REJECT
                elf_la_u, prf_la_u, exp_la_u = _build_u32_leaky_addr_subject(is_x86, td)
                cases.append((f"neg_u32_leaky_addr_{tag}", elf_la_u, prf_la_u, exp_la_u, 0))

                # 2. Paired last-4-bytes OK (`buf.u32(n-4)`) vs 1-past-end OOB (`buf.u32(n-3)`)
                (elf_ok, prf_ok, exp_ok, (bok, cok, tok, mok)), (elf_oob, prf_oob, exp_oob, _) = _build_u32_oob_pair(is_x86, td)
                cases.append((f"pos_u32_last_ok_{tag}", elf_ok, prf_ok, exp_ok, 1))
                cases.append((f"neg_u32_oob_1byte_{tag}", elf_oob, prf_oob, exp_oob, 0))

                # 2b. Mutate `OP_LDR_U32_MEM` machine word in `.text` (32-bit ldr -> 8-bit ldrb / bad opcode) -> REJECT
                elf_ok_mut = bytearray(elf_ok)
                ok_tsec = ode_audit.parse_elf64(elf_ok)["by_name"][".text"][0]
                ok_toff, ok_tsz = ok_tsec["offset"], ok_tsec["size"]
                ok_ldr_ir = [i for i, x in enumerate(mok["fn_metas"][0]["insns"]) if x[0] == OP_LDR_U32_MEM][0]
                if is_x86 == 0:
                    w_idx = ok_ldr_ir // 2
                    elf_ok_mut[ok_toff + w_idx * 4 + 3] ^= 0x80
                else:
                    ok_code = bytes(elf_ok_mut[ok_toff:ok_toff + ok_tsz])
                    pos_x = 0
                    for _k in range(ok_ldr_ir):
                        pos_x += _x86_ilen17(ok_code, pos_x)
                    l_x = _x86_ilen17(ok_code, pos_x)
                    op_off = pos_x + (1 if l_x == 3 else 0)
                    elf_ok_mut[ok_toff + op_off] ^= 0x02
                cases.append((f"neg_u32_opcode_tamper_{tag}", bytes(elf_ok_mut), prf_ok, exp_ok, 0))

                # 2c. Surgically mutate `OP_LDR_U32_MEM` fresh-var upper-bound row (`4294967295` -> `4294967294`) -> REJECT
                bok_hi = bytearray(bok)
                ldr_si_ok = [i for i, nd in enumerate(mok["fn_metas"][0]["nodes"])
                             if mok["fn_metas"][0]["insns"][nd["pc"]][0] == OP_LDR_U32_MEM][0]
                ldr_nd_ok = mok["fn_metas"][0]["nodes"][ldr_si_ok]
                ldr_succ_ok = ldr_nd_ok["succ0"]
                pred_nf_ok = _state_nf(bok_hi, 0, ldr_si_ok)
                v_new_ok = _state_nv(tok, 0, ldr_succ_ok)
                hi_row_off = _state_fact_row_off(bok_hi, 0, ldr_succ_ok, pred_nf_ok + 1)
                self.assertEqual(_read_cell95(bok_hi, hi_row_off), 4294967295)
                self.assertEqual(_read_cell95(bok_hi, hi_row_off + v_new_ok * 16), -1)
                _write_cell95(bok_hi, hi_row_off, 4294967294)
                cases.append((f"neg_u32_fresh_hi_forgery_{tag}", elf_ok, pack_stage16_proof_container(bytes(bok_hi), cok, tok), exp_ok, 0))

                # 3. Real compiled 2-fn buffer-passing CT module (`caller_slice_ct` -> `ct_slice_neq`)
                elf_sl, prf_sl, exp_sl, (bsl, csl, tsl, msl) = _build_slice_ct_module_subject(is_x86, td)
                cases.append((f"pos_slice_ct_{tag}", elf_sl, prf_sl, exp_sl, 1))
                if is_x86 == host_is_x86:
                    host_slice_elf = elf_sl

                # 3b. Isolated buffer-passing `OP_CALL` OOB slice (`off + m <= n + 1`, all callee pre genuinely proved) -> REJECT
                elf_so, prf_so, exp_so, _ = _build_slice_ct_module_subject(is_x86, td, oob_slice=True)
                cases.append((f"neg_call_buf_oob_slice_{tag}", elf_so, prf_so, exp_so, 0))

                # 3c. Confidentiality laundering across `OP_CALL` (`p_bp=0` -> `c_bp=1`) -> REJECT
                elf_la, prf_la, exp_la, _ = _build_slice_ct_module_subject(is_x86, td, launder_bp=True)
                cases.append((f"neg_call_buf_launder_bp_{tag}", elf_la, prf_la, exp_la, 0))

                # 3d. Unauthorized callee buffer (`p_nb=0`, `c_nb=2`) -> REJECT
                elf_nb, prf_nb, exp_nb, _ = _build_slice_ct_module_subject(is_x86, td, no_parent_bufs=True)
                cases.append((f"neg_call_buf_no_parent_{tag}", elf_nb, prf_nb, exp_nb, 0))

                # 3e. Isolated range-mode `OP_CALL` upper-bound mismatch (callee validly `[0, 2]`, caller succ forged `<= 1`) -> REJECT
                elf_s2, _prf_s2, exp_s2, (bs2, cs2, ts2, ms2) = _build_slice_ct_module_subject(is_x86, td, callee_hi=2)
                bs2_m = bytearray(bs2)
                call_si2 = [i for i, nd in enumerate(ms2["fn_metas"][1]["nodes"])
                            if ms2["fn_metas"][1]["insns"][nd["pc"]][0] == 18][0]
                c_nd2 = ms2["fn_metas"][1]["nodes"][call_si2]
                c_succ2 = c_nd2["succ0"]
                v_new2 = _state_nv(ts2, 1, c_succ2)
                c_hi_off = _state_fact_row_off(bs2_m, 1, c_succ2, _state_nf(bs2_m, 1, call_si2) + 1)
                self.assertEqual(_read_cell95(bs2_m, c_hi_off), 2)
                self.assertEqual(_read_cell95(bs2_m, c_hi_off + v_new2 * 16), -1)
                _write_cell95(bs2_m, c_hi_off, 1)
                cases.append((f"neg_call_range_hi_mismatch_{tag}", elf_s2, pack_stage16_proof_container(bytes(bs2_m), cs2, ts2), exp_s2, 0))

                # 3f. Isolated `call_bufs17` cert tampers (`p_bi`, `o_len`, `o_lo`, `o_hi` on entry 0 + `o_hi` on 2nd entry j=1) -> REJECT
                st_off_c = struct.unpack_from("<I", tsl, 16 + 1 * 64 + 12)[0]
                call_si = [i for i, nd in enumerate(msl["fn_metas"][1]["nodes"])
                           if msl["fn_metas"][1]["insns"][nd["pc"]][0] == 18][0]
                cbuf_off = struct.unpack_from("<I", tsl, st_off_c + call_si * 16 + 12)[0]
                _pbi, _olen, _olo, _om0, _om1, _ohi = struct.unpack_from("<6I", csl, cbuf_off)
                _pbi1, _olen1 = struct.unpack_from("<2I", csl, cbuf_off + 32)
                for lbl_k, field_off, bad_val in (
                    ("bad_pbi", 0, 2),
                    ("neg_len_cert", 4, _olo),
                    ("lo_oob_cert", 8, _olen),
                    ("hi_oob_cert", 20, _olen),
                    ("second_entry_hi", 32 + 20, _olen1),
                ):
                    csl_m = bytearray(csl)
                    struct.pack_into("<I", csl_m, cbuf_off + field_off, bad_val)
                    cases.append((f"neg_call_buf_{lbl_k}_{tag}", elf_sl, pack_stage16_proof_container(bsl, bytes(csl_m), tsl), exp_sl, 0))

                # 3g. Range-mode `OP_CALL` missing `s_nv = nv + 1` -> REJECT
                tsl_nv = bytearray(tsl)
                succ_si = msl["fn_metas"][1]["nodes"][call_si]["succ0"]
                cur_nv = struct.unpack_from("<I", tsl_nv, st_off_c + call_si * 16 + 8)[0]
                struct.pack_into("<I", tsl_nv, st_off_c + succ_si * 16 + 8, cur_nv)
                cases.append((f"neg_call_range_no_nv_inc_{tag}", elf_sl, pack_stage16_proof_container(bsl, csl, bytes(tsl_nv)), exp_sl, 0))

                # 3h. `.rela.text` target tamper on real 2-fn `caller_slice_ct` -> REJECT
                elf_sl_tamper = bytearray(elf_sl)
                sl_parsed = ode_audit.parse_elf64(elf_sl)
                rsec = sl_parsed["by_name"][".rela.text"][0]
                r_off, r_info, r_add = struct.unpack_from("<QQq", elf_sl_tamper, rsec["offset"])
                sym_caller = [idx for idx, s in enumerate(sl_parsed["symbols"]) if s["name"] in ("caller_slice_ct", "top")][0]
                struct.pack_into("<Q", elf_sl_tamper, rsec["offset"] + 8, (sym_caller << 32) | (r_info & 0xFFFFFFFF))
                cases.append((f"neg_slice_ct_rela_tamper_{tag}", bytes(elf_sl_tamper), prf_sl, exp_sl, 0))

                # 3i. Positive buffered exact-return `OP_CALL` (`c_nb=1, c_ur=0`) + nonzero `want_lo=1` range `OP_CALL` + isolated `lo` mismatch
                elf_ex, prf_ex, exp_ex, _ = _build_exact_buf_call_subject(is_x86, td)
                cases.append((f"pos_call_exact_buf_{tag}", elf_ex, prf_ex, exp_ex, 1))
                elf_lo, prf_lo, exp_lo, (blo, clo, tlo, mlo) = _build_range_lo1_call_subject(is_x86, td)
                cases.append((f"pos_call_range_lo1_{tag}", elf_lo, prf_lo, exp_lo, 1))
                blo_m = bytearray(blo)
                call_si_lo = [i for i, nd in enumerate(mlo["fn_metas"][1]["nodes"])
                              if mlo["fn_metas"][1]["insns"][nd["pc"]][0] == 18][0]
                nd_lo = mlo["fn_metas"][1]["nodes"][call_si_lo]
                succ_lo = nd_lo["succ0"]
                v_new_lo = _state_nv(tlo, 1, succ_lo)
                lo_row_off = _state_fact_row_off(blo_m, 1, succ_lo, _state_nf(blo_m, 1, call_si_lo))
                self.assertEqual(_read_cell95(blo_m, lo_row_off), -1)
                self.assertEqual(_read_cell95(blo_m, lo_row_off + v_new_lo * 16), 1)
                _write_cell95(blo_m, lo_row_off, -2)
                cases.append((f"neg_call_range_lo_mismatch_{tag}", elf_lo, pack_stage16_proof_container(bytes(blo_m), clo, tlo), exp_lo, 0))

                # 4. Stage-16 regression subjects (`ct_bytes_eq`, `hl_mem_sum`, `multi_fn_ct`)
                e_ct, _, _, _, p_ct, x_ct, _ = _build_ct_bytes_eq_subject(is_x86)
                cases.append((f"reg_ct_bytes_eq_{tag}", e_ct, p_ct, x_ct, 1))
                e_sum, _, _, _, p_sum, x_sum, _ = _build_hl_mem_sum_subject(is_x86, td)
                cases.append((f"reg_hl_mem_sum_{tag}", e_sum, p_sum, x_sum, 1))
                e_mul, _, _, _, p_mul, x_mul, _ = _build_multi_fn_ct_subject(is_x86, td)
                cases.append((f"reg_multi_fn_ct_{tag}", e_mul, p_mul, x_mul, 1))

            # Execute all cases through the verified Stage-17 binary!
            sym_name = f"ode_{EXPECTED_STAGE17_CONTRACT}"
            _run_native_cases(host_obj, sym_name, cases, td)

            # Execute real compiled Stage-17 subjects natively on host silicon!
            _run_subject17_oracle(host_u32_elf, host_slice_elf, td)


if __name__ == "__main__":
    unittest.main()



