#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 16 (`examples/verifier/verifier_stage16.ode`).

Verifies the memory-safe + trace-independence (`trace depends on ...`) dual-ISA
ELF64 `.o` contract auditor
`v_verify_ct_mem_elf64(elf, en, proof, pn, expect, xn) -> {0, 1}` in 100% pure
portable High-Level Ode composing Stage 14 (`s14`) and Stage 8 (`s8`) by BLAKE3
digest:
  1. Packs and dual-verifies (`odeverify` + `ode-verify2` = `shown`) on BOTH
     x86-64 and AArch64 with identical nameless contract ID
     `EXPECTED_STAGE16_CONTRACT` and 100% `.text` coverage (0 hooks, 0 undefs,
     `needs none`).
  2. Executes Stage 16 natively on real host silicon (Linux x86-64 ELF or Apple
     Silicon AArch64 `MAP_JIT`) verifying REAL compiled ELF64 `.o` binaries of
     `ct_bytes_eq` (`proof-core/examples/hasher/hash_eq_ct.ode`) and
     `hl_mem_sum` on BOTH `arm64` and `x86_64`, plus real compiled adversarial
     binaries (data-dependent branch, data-dependent memory address, out-of-bounds
     byte load, loop-header trace laundering, callee range-want / trace-input
     attacks, ExpectedContract16 binding attacks, and ELF/reloc tampering).
  3. Independent subject-module execution oracle: executes the verified
     `ct_bytes_eq` and `hl_mem_sum` ELF64 `.o` binaries directly on real host
     silicon and compares their hardware return values against the mathematical
     specifications across boundary and interior byte buffers.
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
HASHER = os.path.join(HERE, "examples", "hasher")

for p in (HERE, LANG, KCHECK):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_canon
import odec
import ode_unified
from test_verifier_stage9 import (
    DEAD,
    _build_farkas_cert,
    _enc_row95,
    _r_add,
    _r_const,
    _r_neg,
    _r_sub,
    _r_var,
)
from test_verifier_stage13 import (
    _append_aligned,
    _jcc_guard_rows,
    _r_ge,
    _r_le,
    _run_native_cases,
)
from test_verifier_stage14 import (
    X86_HW_TO_R16,
    _build_call16_cert,
    _build_place16_cert,
    _compile_multi_elf,
    _decode_arm64_fn_s14,
    _m,
)

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARM_MACHINE = platform.machine() in ("arm64", "aarch64")
IS_MAC_ARM = platform.system() == "Darwin" and ARM_MACHINE

EXPECTED_STAGE16_CONTRACT = "opzzusu2h4snpbkrgnw2kpcfqpsyrk5jgmtm6f4iprndcg3praoq"

TBUF16_MAGIC = 909199444   # 0x36315454 ("TT16")
EXPECT16_MAGIC = 909198149 # 0x36314545 ("EE16")

OP_LDRB_MEM = 19
OP_AND_REG = 20
OP_AND_IMM = 21
OP_SHR_IMM = 22
OP_LEA_ADD = 23


def _pack_stage16_arch(args):
    src_path, arch, obj, prf = args
    cache_dir = os.environ.get("ODE_STAGE16_PREBUILT_DIR")
    if cache_dir:
        tag = "x86_64" if arch == "x86_64" else "arm64"
        co = os.path.join(cache_dir, f"s16_{tag}.o")
        cp = os.path.join(cache_dir, f"s16_{tag}.proof")
        cd = os.path.join(cache_dir, f"s16_{tag}.src.b3")
        with open(src_path, "rb") as sf:
            src_b3 = ode_canon.blake3_b32(sf.read())
        if os.path.isfile(co) and os.path.isfile(cp) and os.path.isfile(cd):
            with open(cd, "r", encoding="utf-8") as df:
                cached_b3 = df.read().strip()
            if cached_b3 == src_b3:
                shutil.copy2(co, obj)
                shutil.copy2(cp, prf)
                res = ode_audit.audit_binary(
                    obj, proof_path=prf, expect_contract=EXPECTED_STAGE16_CONTRACT, verifier="both",
                )
                return arch, obj, res

    tool = os.path.join(LANG, "ode_tool.py")
    cmd = [
        sys.executable, tool, "pack", src_path,
        "--fn", "v_verify_ct_mem_elf64",
        "--target", arch, "--c-abi",
        "--verifier", "both",
        "--store", VER, "--store", TASKS, "--store", os.path.join(ROOT, "std"),
        "--out", obj, "--proof", prf,
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"Stage 16 pack failed on {arch} (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_STAGE16_CONTRACT, verifier="both",
    )
    return arch, obj, res


def pack_stage16_proof_container(bundle_bytes, certs_bytes, tbuf_bytes):
    """Wrap `(bundle, certs, tbuf)` in Stage 16's 24-byte `.proof` header."""
    b_off = 24
    b_len = len(bundle_bytes)
    pad1 = (-b_len) & 7
    c_off = b_off + b_len + pad1
    c_len = len(certs_bytes)
    pad2 = (-c_len) & 7
    t_off = c_off + c_len + pad2
    t_len = len(tbuf_bytes)
    hdr = struct.pack("<6I", b_off, b_len, c_off, c_len, t_off, t_len)
    return hdr + bundle_bytes + (b"\x00" * pad1) + certs_bytes + (b"\x00" * pad2) + tbuf_bytes


def build_expected_contract16(
    is_x86, sym_name, n_args, max_clob, init_pub_mask, ret_pub_req,
    bufs, use_range_want, want_lo, want_hi, want_row, pre_facts,
):
    """Encode Bob's independently supplied `ExpectedContract16` manifest."""
    assert len(bufs) <= 4
    name_bytes = sym_name.encode("ascii")
    name_off = 96
    cur = (name_off + len(name_bytes) + 7) & ~7
    want_off = cur
    if not use_range_want:
        cur = want_off + 512
    pre_off = cur
    total = pre_off + len(pre_facts) * 512
    buf = bytearray(total)
    struct.pack_into(
        "<16I", buf, 0,
        EXPECT16_MAGIC, is_x86, n_args, max_clob,
        init_pub_mask, ret_pub_req, len(bufs), 1 if use_range_want else 0,
        want_lo, want_hi, len(name_bytes), name_off,
        want_off, len(pre_facts), pre_off, 0,
    )
    for bi, (bl, ll, bp) in enumerate(bufs):
        struct.pack_into("<4H", buf, 64 + bi * 8, bl, ll, bp, 0)
    buf[name_off:name_off + len(name_bytes)] = name_bytes
    if not use_range_want:
        buf[want_off:want_off + 512] = _enc_row95(want_row)
    for i, pf in enumerate(pre_facts):
        buf[pre_off + i * 512:pre_off + (i + 1) * 512] = _enc_row95(pf)
    return bytes(buf)


def _decode_arm64_fn_s16(code, fn_off, rela_map, sym_to_fi):
    """Decode an AArch64 function body into Stage-16 (op, a, b, imm) records."""
    assert len(code) % 4 == 0
    insns = []
    n_calls = 0
    for wi in range(len(code) // 4):
        w = struct.unpack_from("<I", code, wi * 4)[0]
        if (w >> 10) == 937984:  # ldrb wD, [xAddr, 0]
            insns.extend([(OP_LDRB_MEM, w & 31, (w >> 5) & 31, 0), (13, 0, 0, 0)])
        elif (w >> 21) == 1104 and ((w >> 10) & 63) == 0:  # and xD, xN, xM
            rd, rn, rm = w & 31, (w >> 5) & 31, (w >> 16) & 31
            insns.extend([(2, rd, rn, 0), (OP_AND_REG, rd, rm, 0)])
        elif (w >> 22) == 845 and ((w >> 10) & 63) == 63:  # lsr xD, xN, #sh
            rd, rn, sh = w & 31, (w >> 5) & 31, (w >> 16) & 63
            insns.extend([(2, rd, rn, 0), (OP_SHR_IMM, rd, 0, sh)])
        elif (w >> 10) == 2396167:  # and xD, xN, #255
            rd, rn = w & 31, (w >> 5) & 31
            insns.extend([(2, rd, rn, 0), (OP_AND_IMM, rd, 0, 255)])
        else:
            one_ins, one_c = _decode_arm64_fn_s14(code[wi * 4:(wi + 1) * 4], fn_off + wi * 4, rela_map, sym_to_fi)
            # Re-base branch targets from relative wi=0 back to real wi
            for op, a, b, imm in one_ins:
                if op in (10, 11):
                    imm = 2 * wi + imm
                insns.append((op, a, b, imm))
            n_calls += one_c
    return insns, n_calls


def _x86_ilen16(code, pc):
    n = len(code)
    b0 = code[pc]
    if b0 in (0xC3, 0x90):
        return 1
    if b0 in (0xEB, 0x72, 0x73, 0x76, 0x77, 0x74, 0x75):
        return 2
    if b0 in (0xE8, 0xE9):
        return 5
    if b0 == 0x0F:
        b1 = code[pc + 1]
        if 0x82 <= b1 <= 0x87:
            return 6
        if b1 == 0xB6:
            return 3
    if 0x40 <= b0 <= 0x4F:
        b1 = code[pc + 1]
        if b1 == 0x0F and code[pc + 2] == 0xB6:
            return 4
        if b0 in (0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4D, 0x4E, 0x4F) and b1 == 0x8D:
            return 4
        if b0 in (0x48, 0x49, 0x4C, 0x4D):
            if b1 in (0x89, 0x01, 0x29, 0x39, 0x21):
                return 3
            if b1 in (0x83, 0xC1):
                return 4
            if b1 in (0xC7, 0x81):
                return 7
            if b0 == 0x48 and b1 in (0x05, 0x25):
                return 6
    raise AssertionError(f"x86 byte seq {code[pc:pc+4].hex(' ')} not handled at pc={pc}")


def _decode_x86_fn_s16(code, fn_off, rela_map, sym_to_fi):
    """Decode an x86-64 function body into Stage-16 (op, a, b, imm) records."""
    pc = 0
    offs, lens = [], []
    while pc < len(code):
        l = _x86_ilen16(code, pc)
        offs.append(pc)
        lens.append(l)
        pc += l
    off_to_idx = {o: i for i, o in enumerate(offs)}
    jcc8_map = {0x72: 0, 0x73: 1, 0x76: 2, 0x77: 3, 0x74: 4, 0x75: 5}
    jcc32_map = {0x82: 0, 0x83: 1, 0x86: 2, 0x87: 3, 0x84: 4, 0x85: 5}
    rr_map = {0x89: 2, 0x01: 3, 0x29: 5, 0x39: 8, 0x21: OP_AND_REG}
    ri_map = {0: 4, 5: 6, 7: 9, 4: OP_AND_IMM}
    insns = []
    n_calls = 0
    for o, l in zip(offs, lens):
        b0 = code[o]
        if l == 1:
            insns.append((12, 0, 0, 0) if b0 == 0xC3 else (13, 0, 0, 0))
        elif l == 2:
            rel = code[o + 1] - (256 if code[o + 1] >= 128 else 0)
            tgt = off_to_idx[o + 2 + rel]
            insns.append((11, 0, 0, tgt) if b0 == 0xEB else (10, jcc8_map[b0], 0, tgt))
        elif l == 5 and b0 == 0xE8:
            sym_idx, r_type, r_add = rela_map[fn_off + o + 1]
            assert r_type in (2, 4) and r_add == -4
            insns.append((18, 0, 0, sym_to_fi[sym_idx]))
            n_calls += 1
        elif l == 5 and b0 == 0xE9:
            rel = struct.unpack_from("<i", code, o + 1)[0]
            insns.append((11, 0, 0, off_to_idx[o + 5 + rel]))
        elif l == 6 and b0 == 0x0F:
            rel = struct.unpack_from("<i", code, o + 2)[0]
            insns.append((10, jcc32_map[code[o + 1]], 0, off_to_idx[o + 6 + rel]))
        elif l == 3 and b0 == 0x0F and code[o + 1] == 0xB6:
            m = code[o + 2]
            assert (m >> 6) == 0 and (m & 7) not in (4, 5)
            insns.append((OP_LDRB_MEM, X86_HW_TO_R16[(m >> 3) & 7], X86_HW_TO_R16[m & 7], 0))
        elif l == 4 and code[o + 1] == 0x0F and code[o + 2] == 0xB6:
            m = code[o + 3]
            assert (m >> 6) == 0
            r_hi = ((b0 >> 2) & 1) * 8
            b_hi = (b0 & 1) * 8
            assert (m & 7) not in (4, 5)
            insns.append((OP_LDRB_MEM, X86_HW_TO_R16[r_hi + ((m >> 3) & 7)], X86_HW_TO_R16[b_hi + (m & 7)], 0))
        elif l == 4 and code[o + 1] == 0x8D:
            m, sib = code[o + 2], code[o + 3]
            assert (m >> 6) == 0 and (m & 7) == 4 and (sib >> 6) == 0
            dst = X86_HW_TO_R16[((b0 >> 2) & 1) * 8 + ((m >> 3) & 7)]
            idx = X86_HW_TO_R16[((b0 >> 1) & 1) * 8 + ((sib >> 3) & 7)]
            base = X86_HW_TO_R16[(b0 & 1) * 8 + (sib & 7)]
            insns.append((OP_LEA_ADD, dst, base, idx))
        elif l == 6 and b0 == 0x48 and code[o + 1] in (0x05, 0x25):
            imm = struct.unpack_from("<I", code, o + 2)[0]
            insns.append((4 if code[o + 1] == 0x05 else OP_AND_IMM, 0, 0, imm))
        elif l == 4 and code[o + 1] == 0xC1:
            m, imm8 = code[o + 2], code[o + 3]
            assert (m >> 6) == 3 and ((m >> 3) & 7) == 5
            dst = X86_HW_TO_R16[(b0 & 1) * 8 + (m & 7)]
            insns.append((OP_SHR_IMM, dst, 0, imm8))
        elif l == 3:
            m = code[o + 2]
            assert (m >> 6) == 3
            rm = X86_HW_TO_R16[(b0 & 1) * 8 + (m & 7)]
            rg = X86_HW_TO_R16[((b0 >> 2) & 1) * 8 + ((m >> 3) & 7)]
            insns.append((rr_map[code[o + 1]], rm, rg, 0))
        elif l == 4 and code[o + 1] == 0x83:
            m, imm8 = code[o + 2], code[o + 3]
            assert (m >> 6) == 3
            ext = (m >> 3) & 7
            rm_hw = (b0 & 1) * 8 + (m & 7)
            if rm_hw == 4:
                insns.append((14 if ext == 5 else 15, 0, 0, imm8))
            else:
                insns.append((ri_map[ext], X86_HW_TO_R16[rm_hw], 0, imm8))
        elif l == 7 and code[o + 1] in (0xC7, 0x81):
            m = code[o + 2]
            imm = struct.unpack_from("<I", code, o + 3)[0]
            assert (m >> 6) == 3
            rm = X86_HW_TO_R16[(b0 & 1) * 8 + (m & 7)]
            if code[o + 1] == 0xC7:
                assert ((m >> 3) & 7) == 0
                insns.append((1, rm, 0, imm))
            else:
                insns.append((ri_map[(m >> 3) & 7], rm, 0, imm))
        else:
            raise AssertionError(f"unknown x86 insn at {o} len={l}: {code[o:o+l].hex(' ')}")
    return insns, n_calls


def _pub_set_bit(pm, r, val):
    return (pm | (1 << r)) if val else (pm & ~(1 << r))


def _cert_le_const(facts, row, bound, certs_buf):
    goal = list(row)
    goal[0] -= (bound + 1)
    return _append_aligned(certs_buf, _build_farkas_cert(facts, goal))


def _cert_ge_const(facts, row, bound, certs_buf):
    goal = _r_neg(row)
    goal[0] += (bound - 1) if bound > 0 else -1
    return _append_aligned(certs_buf, _build_farkas_cert(facts, goal))


def _cert_ldrb_bounds(facts, addr_row, base_row, len_row, certs_buf, allow_dummy_oob=False):
    g0 = _r_sub(base_row, addr_row)
    g0[0] -= 1
    c0 = _append_aligned(certs_buf, _build_farkas_cert(facts, g0))
    mid = _r_sub(addr_row, base_row)
    g1 = _r_sub(mid, len_row)
    if allow_dummy_oob:
        # Confirm upper bound `addr - base - len < 0` is genuinely unprovable (not a false catch!)
        assert g1 == [0] * 32, f"expected exact 1-past-end goal [0,...], got {g1[:6]}"
        try:
            _build_farkas_cert(facts, g1)
        except AssertionError:
            hi_cert = b"\x00" * 544
        else:
            raise AssertionError("expected OOB Farkas proof to be impossible")
    else:
        hi_cert = _build_farkas_cert(facts, g1)
    c1_bytes = _enc_row95(mid) + hi_cert
    c1 = _append_aligned(certs_buf, c1_bytes)
    return c0, c1


def _build_fn_prog_states16(insns, fn_spec, all_specs, is_x86, certs_buf):
    """Build Stage-16 `(prog_bytes, states_bytes, trace_states, meta)` for one function."""
    n_args = fn_spec["n_args"]
    pre_facts = fn_spec["pre_facts"]
    want_row = fn_spec.get("want_row") or _r_const(0)
    use_range_want = bool(fn_spec.get("use_range_want", False))
    want_lo = fn_spec.get("want_lo", 0)
    want_hi = fn_spec.get("want_hi", 0)
    places = fn_spec.get("places") or {}
    clobber_mask = fn_spec["clobber_mask"]
    init_pub_mask = fn_spec["init_pub_mask"]
    bufs = fn_spec.get("bufs") or []
    ldrb_buf_idx = fn_spec.get("ldrb_buf_idx") or {}
    shr_hi_map = fn_spec.get("shr_hi_map") or {}
    and_hi_map = fn_spec.get("and_hi_map") or {}

    row_pool = []
    def alloc_rows(rows):
        idx = len(row_pool)
        for r in rows:
            row_pool.append(list(r))
        return idx

    alloc_rows([[0] * 32])  # row 0 = zero row (at rows_off)

    alloc_rows([[0] * 32])  # row 0 = zero row

    nodes = []
    tstates = []
    def new_node(pc, regs, facts, flag_valid, flag_row, kind, frame_id, rv, fm,
                 pm, fp, nv, aux=0, meas_row=0, reg_row=None, fact_row=None):
        si = len(nodes)
        nd = {
            "si": si, "pc": pc, "n_facts": len(facts),
            "reg_row": alloc_rows(regs) if reg_row is None else reg_row,
            "flag_row": flag_row,
            "fact_row": (alloc_rows(facts) if facts else 0) if fact_row is None else fact_row,
            "flag_valid": flag_valid,
            "succ0": DEAD, "succ1": DEAD, "cert0": 0, "cert1": 0,
            "kind": kind, "place_off": 0, "meas_row": meas_row,
            "frame_id": frame_id, "rv": rv, "fm": fm,
            "regs": [list(r) for r in regs], "facts": [list(f) for f in facts],
            "pm": pm, "fp": fp, "nv": nv,
        }
        nodes.append(nd)
        tstates.append([pm, fp, nv, aux])
        return si

    init_regs = [_r_var(k + 1) for k in range(16)]
    init_rv = ((1 << n_args) - 1) if is_x86 == 0 else (((1 << n_args) - 1) << 1)
    entry_si = new_node(0, init_regs, pre_facts, 0, 0, 0, 0, init_rv, 0, init_pub_mask, 0, 16)
    place_header_si = {}
    work = []

    def emit_arrival(pc, regs, facts, frame_id, rv, fm, pm, fp, nv, reg_row=None, fact_row=None):
        pl = places[pc]
        hi = place_header_si.get(pc)
        is_back = hi is not None
        arr_si = new_node(pc, regs, facts, 0, 0, 1, frame_id, rv, fm, pm, fp, nv, reg_row=reg_row, fact_row=fact_row)
        if not is_back:
            meas_row = alloc_rows([pl["measure"]]) if pl.get("measure") is not None else 0
            h_pm = pl["pub_mask"]
            h_nv = pl.get("n_vars", 16)
            hi = new_node(pc, pl["regs"], pl["facts"], 0, 0, 0, -1, pl["rv"], pl["fm"],
                          h_pm, 0, h_nv, meas_row=meas_row)
            nodes[hi]["frame_id"] = hi
            place_header_si[pc] = hi
            work.append(hi)
        hi_nd = nodes[hi]
        nodes[arr_si]["succ0"] = hi
        sub = pl["subst"](is_back, regs, nv) if callable(pl["subst"]) else pl["subst"]
        sub_full = {k: sub.get(k, _r_var(k)) for k in range(1, pl.get("n_vars", 16) + 1)}
        p_off = _build_place16_cert(
            nodes[arr_si]["regs"], nodes[arr_si]["facts"],
            hi_nd["regs"], hi_nd["facts"], pl["measure"], pl["rv"],
            pl.get("n_vars", 16), sub_full, is_back, certs_buf,
        )
        nodes[arr_si]["place_off"] = p_off
        return arr_si

    def step_to(pc, regs, facts, fv, fr, frame_id, rv, fm, pm, fp, nv, reg_row=None, fact_row=None):
        if pc in places:
            return emit_arrival(pc, regs, facts, frame_id, rv, fm, pm, fp, nv, reg_row=reg_row, fact_row=fact_row)
        si = new_node(pc, regs, facts, fv, fr, 0, frame_id, rv, fm, pm, fp, nv, reg_row=reg_row, fact_row=fact_row)
        work.append(si)
        return si

    work.append(entry_si)
    while work:
        si = work.pop(0)
        nd = nodes[si]
        pc = nd["pc"]
        op, a, b, imm = insns[pc]
        regs, facts = nd["regs"], nd["facts"]
        fv, fr, fid, rv, fm = nd["flag_valid"], nd["flag_row"], nd["frame_id"], nd["rv"], nd["fm"]
        rr, frow = nd["reg_row"], nd["fact_row"]
        pm, fp, nv = nd["pm"], nd["fp"], nd["nv"]
        if op == 12:  # RET
            if use_range_want:
                nd["cert0"] = _cert_ge_const(facts, regs[0], want_lo, certs_buf)
                nd["cert1"] = _cert_le_const(facts, regs[0], want_hi, certs_buf)
            else:
                g0 = _r_sub(want_row, regs[0]); g0[0] -= 1
                g1 = _r_sub(regs[0], want_row); g1[0] -= 1
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g0))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g1))
        elif op == 13:  # NOP
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=rr, fact_row=frow)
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
            nfp = fp if nfv else 0
            nd["succ0"] = step_to(pc + 1, nregs, facts, nfv, fr if nfv else 0, fid, nrv, fm, npm, nfp, nv, fact_row=frow)
        elif op in (8, 9):
            fa = list(regs[a])
            fb = list(regs[b]) if op == 8 else _r_const(imm)
            nfr = alloc_rows([fa, fb])
            nfp = (((pm >> a) & 1) & ((pm >> b) & 1)) if op == 8 else ((pm >> a) & 1)
            nd["succ0"] = step_to(pc + 1, regs, facts, 1, nfr, fid, rv, fm, pm, nfp, nv, reg_row=rr, fact_row=frow)
        elif op == 11:  # JMP
            nd["succ0"] = step_to(imm, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=rr, fact_row=frow)
        elif op == 10:  # JCC
            fa = row_pool[fr]
            fb = row_pool[fr + 1]
            for side, tgt_pc, s_key, c_key in ((0, imm, "succ0", "cert0"), (1, pc + 1, "succ1", "cert1")):
                g_rows, _ = _jcc_guard_rows(a, fa, fb, side)
                nd[s_key] = step_to(tgt_pc, regs, facts + g_rows, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=rr)
                nd[c_key] = 0
        elif op == 14:  # SUB_SP imm
            nfm = imm << 16
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nfp = fp if nfv else 0
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, nfm, pm, nfp, nv, reg_row=rr, fact_row=frow)
        elif op == 15:  # ADD_SP imm
            nfm = 0
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nfp = fp if nfv else 0
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, nfm, pm, nfp, nv, reg_row=rr, fact_row=frow)
        elif op in (16, 17):  # STR_LR / LDR_LR (arm64)
            sp_d = fm >> 16
            nfm = (sp_d << 16) | (imm << 4) | 1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, nfm, pm, fp, nv, reg_row=rr, fact_row=frow)
        elif op == 18:  # CALL
            cspec = all_specs[imm]
            co, ret_vec, _ = _build_call16_cert(regs, facts, cspec, is_x86, certs_buf)
            nd["place_off"] = co
            nregs = [list(r) for r in regs]
            nregs[0] = ret_vec
            c_cm = cspec["clobber_mask"]
            nrv = (rv & ~c_cm) | 1
            npm = pm & ~c_cm
            if cspec["ret_pub_req"]:
                npm |= 1
            if is_x86 == 0:
                sp_d = fm >> 16
                slot = (fm >> 4) & 0xFFF
                nfm = (sp_d << 16) | (slot << 4) | 2
            else:
                nfm = fm
            nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, nrv, nfm, npm, 0, nv, fact_row=frow)
        elif op == OP_LDRB_MEM:
            bi = ldrb_buf_idx[pc]
            bl, ll, bp = bufs[bi]
            tstates[si][3] = bi
            c0, c1 = _cert_ldrb_bounds(
                facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], certs_buf,
                allow_dummy_oob=fn_spec.get("allow_dummy_oob", False),
            )
            nd["cert0"], nd["cert1"] = c0, c1
            v_new = nv + 1
            nregs = [list(r) for r in regs]
            nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(255))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, bp), 0, v_new)
        elif op == OP_AND_REG:
            hi = and_hi_map.get(pc, 255)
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
            assert imm == 255
            tstates[si][3] = 255
            v_new = nv + 1
            nregs = [list(r) for r in regs]
            nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(255))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new)
        elif op == OP_SHR_IMM:
            hi = shr_hi_map[pc]
            tstates[si][3] = hi
            nd["cert0"] = _cert_ge_const(facts, regs[a], 0, certs_buf)
            nd["cert1"] = _cert_le_const(facts, regs[a], hi, certs_buf)
            q_hi = hi >> imm
            v_new = nv + 1
            nregs = [list(r) for r in regs]
            nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(q_hi))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new)
        elif op == OP_LEA_ADD:
            nregs = [list(r) for r in regs]
            nregs[a] = _r_add(regs[b], regs[imm])
            g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
            g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            npb = ((pm >> b) & 1) & ((pm >> imm) & 1)
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), fp, nv)
        else:
            raise AssertionError(f"unknown op {op} at pc={pc}")

    # Encode prog_bytes + states_bytes
    insns_bytes = b"".join(struct.pack("<4I", *ins) for ins in insns)
    want_off = 32 + len(insns_bytes)
    pre_off = want_off + 512
    prog_bytes = (
        struct.pack("<8I", len(insns), n_args, len(pre_facts), len(nodes), want_off, pre_off, len(nodes) * 64, 0)
        + insns_bytes + _enc_row95(want_row)
        + b"".join(_enc_row95(f) for f in pre_facts)
    )
    states_hdr = bytearray()
    for nd in nodes:
        states_hdr.extend(struct.pack(
            "<16I",
            nd["pc"], nd["n_facts"], nd["reg_row"], nd["flag_row"], nd["fact_row"], nd["flag_valid"],
            nd["succ0"], nd["succ1"], nd["cert0"], nd["cert1"],
            nd["kind"], nd["place_off"], nd["meas_row"], nd["frame_id"], nd["rv"], nd["fm"],
        ))
    states_bytes = bytes(states_hdr) + b"".join(_enc_row95(r) for r in row_pool)
    return prog_bytes, states_bytes, tstates, {"nodes": nodes, "insns": insns}


def build_stage16_module_bundle(elf_bytes, fn_specs, is_x86):
    """Build Stage-16 `(bundle_bytes, certs_bytes, tbuf_bytes, meta)` for an ELF64 `.o`."""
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

    certs_buf = bytearray(16)  # offset 0 reserved as null
    fn_entries = []
    fn_metas = []
    for fi, sp in enumerate(fn_specs):
        sym_idx, sym = sym_by_name[sp["sym_name"]]
        fn_off = sym["value"]
        fn_sz = sym["size"]
        fn_code = text_data[fn_off:fn_off + fn_sz]
        if is_x86:
            insns, n_calls = _decode_x86_fn_s16(fn_code, fn_off, rela_map, sym_to_fi)
        else:
            insns, n_calls = _decode_arm64_fn_s16(fn_code, fn_off, rela_map, sym_to_fi)
        prog_b, states_b, tstates, fmeta = _build_fn_prog_states16(insns, sp, fn_specs, is_x86, certs_buf)
        fn_entries.append((sp, sym_idx, fn_off, fn_sz, n_calls, prog_b, states_b, tstates))
        fn_metas.append(fmeta)

    n_fns = len(fn_entries)
    tbl_off = 32
    bundle = bytearray(tbl_off + n_fns * 64)
    # Stage 14 bundle header: [0]=n_fns, [4]=text_shndx, [8]=symtab_shndx,
    # [12]=rela_shndx, [16]=tbl_off, [20..28]=0
    struct.pack_into(
        "<8I", bundle, 0,
        n_fns, text_shndx, symtab_shndx, rela_shndx,
        tbl_off, 0, 0, 0,
    )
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

    # Encode parallel tbuf (magic TT16, n_fns, tbl_off=16, flags=0)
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
# Real Compiled ELF64 `.o` Subjects (Positive + Adversarial)
# ---------------------------------------------------------------------------
HL_MEM_SUM_SRC = """def sum_bytes(buf, i, n) {
    if i >= n then 0 else buf[i] + sum_bytes(buf, i + 1, n)
}
fn hl_mem_sum(buf: n bytes, n: number) -> u64
    requires n <= 16
    returns sum_bytes(buf, 0, n) below 4096
    trace depends on buf, n
{
    var acc: u64 := 0
    var i: u64 := 0
    while i < n
        maintains i <= n, acc + sum_bytes(buf, i, n) == sum_bytes(buf, 0, n), acc <= i * 255
        decreases n - i
    {
        acc := acc + buf[i]
        i := i + 1
    }
    return acc
}
"""

MULTI_CT_SRC = """fn callee_add_ct(x: number, y: number) -> u64
    requires x <= 1000, y <= 1000
    returns x + y
    trace depends on x, y
{
    return x + y
}
fn caller_dbl_ct(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns (a + b) + (a + b)
    trace depends on a, b
{
    let s: u64 := callee_add_ct(a, b)
    return s + s
}
"""

LEAKY_BRANCH_SRC = """fn leaky_bytes_eq(a: n bytes, b: n bytes, n: number) -> u64
    requires n <= 64
    returns 0 below 2
    trace depends on a, b, n
{
    var i: u64 := 0
    while i < n
        maintains i <= n
        decreases n - i
    {
        let xa: u64 := a[i]
        let xb: u64 := b[i]
        if xa != xb { return 0 }
        i := i + 1
    }
    return 1
}
"""

LEAKY_ADDR_SRC = """fn leaky_sbox(tbl: tn bytes, tn: number, key: kn bytes, kn: number) -> u64
    requires tn >= 256, tn <= 4096, kn >= 1, kn <= 64
    returns 0 below 256
    trace depends on tbl, tn, key, kn
{
    let idx: u64 := key[0]
    return tbl[idx]
}
"""


def _compile_single_elf(src_path, fn_name, is_x86):
    arch = "x86_64" if is_x86 else "arm64"
    return odec.compile_info(src_path, fn_name, target=arch)["elf"]


U64_MAX = (1 << 64) - 1


def _buf_pre_facts(base_v, len_v):
    """Ode memory-model axioms for a buffer `(base, len)`: `base >= 0`, `base + len <= 2^64 - 1`."""
    return [_r_ge(_r_var(base_v), _r_const(0)), _r_le(_r_add(_r_var(base_v), _r_var(len_v)), _r_const(U64_MAX))]


def _build_ct_bytes_eq_subject(is_x86):
    """Real production `proof-core/examples/hasher/hash_eq_ct.ode` (`ct_bytes_eq`)."""
    src_path = os.path.join(HASHER, "hash_eq_ct.ode")
    elf = _compile_single_elf(src_path, "ct_bytes_eq", is_x86)
    if is_x86 == 0:
        # arm64: r0=a(v1), r1=b(v2), r2=n(v3); loop at pc=6: r3=i(v4), r4=diff(v5), r8=255
        pre = [_r_ge(_r_var(3), _r_const(0)), _r_le(_r_var(3), _r_const(64))] + _buf_pre_facts(1, 3) + _buf_pre_facts(2, 3)
        h_regs = [_r_const(0) for _ in range(16)]
        h_regs[0], h_regs[1], h_regs[2] = _r_var(1), _r_var(2), _r_var(3)
        h_regs[3], h_regs[4], h_regs[8] = _r_var(4), _r_var(5), _r_const(255)
        h_facts = list(pre) + [_r_ge(_r_var(4), _r_const(0)), _r_sub(_r_var(3), _r_var(4)),
                               _r_ge(_r_var(5), _r_const(0)), _r_le(_r_var(5), _r_const(1))]
        def _sub_arm(is_back, regs, nv):
            s = {1: _r_var(1), 2: _r_var(2), 3: _r_var(3)}
            if not is_back:
                s[4] = _r_const(0); s[5] = _r_const(0)
            else:
                s[4] = list(regs[3]); s[5] = list(regs[4])
            return s
        fn_spec = {
            "sym_name": "ct_bytes_eq", "n_args": 3, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 1,
            "clobber_mask": _m(0, 3, 4, 5, 6, 7, 8),
            "init_pub_mask": _m(0, 1, 2), "ret_pub_req": 0,
            "bufs": [(1, 3, 0), (2, 3, 0)],
            "ldrb_buf_idx": {12: 0, 16: 1}, "and_hi_map": {23: 255}, "shr_hi_map": {29: 511},
            "places": {6: {
                "regs": h_regs, "facts": h_facts, "rv": _m(0, 1, 2, 3, 4, 8), "fm": 0,
                "pub_mask": _m(0, 1, 2, 3, 8), "n_vars": 16,
                "measure": _r_sub(_r_var(3), _r_var(4)), "subst": _sub_arm,
            }},
        }
    else:
        # x86_64: r1=a(v2), r2=b(v3), r3=n(v4); loop at pc=2: r4=i(v5), r7=diff(v6)
        pre = [_r_ge(_r_var(4), _r_const(0)), _r_le(_r_var(4), _r_const(64))] + _buf_pre_facts(2, 4) + _buf_pre_facts(3, 4)
        h_regs = [_r_const(0) for _ in range(16)]
        h_regs[1], h_regs[2], h_regs[3] = _r_var(2), _r_var(3), _r_var(4)
        h_regs[4], h_regs[7] = _r_var(5), _r_var(6)
        h_facts = list(pre) + [_r_ge(_r_var(5), _r_const(0)), _r_sub(_r_var(4), _r_var(5)),
                               _r_ge(_r_var(6), _r_const(0)), _r_le(_r_var(6), _r_const(1))]
        def _sub_x86(is_back, regs, nv):
            s = {2: _r_var(2), 3: _r_var(3), 4: _r_var(4)}
            if not is_back:
                s[5] = _r_const(0); s[6] = _r_const(0)
            else:
                s[5] = list(regs[4]); s[6] = list(regs[7])
            return s
        fn_spec = {
            "sym_name": "ct_bytes_eq", "n_args": 3, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 1,
            "clobber_mask": _m(0, 4, 5, 6, 7),
            "init_pub_mask": _m(1, 2, 3), "ret_pub_req": 0,
            "bufs": [(2, 4, 0), (3, 4, 0)],
            "ldrb_buf_idx": {6: 0, 9: 1}, "shr_hi_map": {15: 511},
            "places": {2: {
                "regs": h_regs, "facts": h_facts, "rv": _m(1, 2, 3, 4, 7), "fm": 0,
                "pub_mask": _m(1, 2, 3, 4), "n_vars": 16,
                "measure": _r_sub(_r_var(4), _r_var(5)), "subst": _sub_x86,
            }},
        }
    bundle, certs, tbuf, meta = build_stage16_module_bundle(elf, [fn_spec], is_x86)
    proof = pack_stage16_proof_container(bundle, certs, tbuf)
    expect = build_expected_contract16(
        is_x86, "ct_bytes_eq", fn_spec["n_args"], fn_spec["clobber_mask"],
        fn_spec["init_pub_mask"], fn_spec["ret_pub_req"], fn_spec["bufs"],
        1, 0, 1, None, fn_spec["pre_facts"],
    )
    return elf, bundle, certs, tbuf, proof, expect, meta


def _r_scale(row, k):
    return [c * k for c in row]


def _build_hl_mem_sum_subject(is_x86, tmpdir):
    """Real compiled `hl_mem_sum(buf, n)` exercising `OP_LEA_ADD` (x86-64) + `OP_LDRB_MEM` + `buf_pub=1`."""
    sp = os.path.join(tmpdir, f"hl_mem_sum_{is_x86}.ode")
    with open(sp, "w", encoding="utf-8") as f:
        f.write(HL_MEM_SUM_SRC)
    elf = _compile_single_elf(sp, "hl_mem_sum", is_x86)
    if is_x86 == 0:
        # arm64: r0=buf(v1), r1=n(v2); loop at pc=4: r8=acc(v3), r9=i(v4)
        pre = [_r_ge(_r_var(2), _r_const(0)), _r_le(_r_var(2), _r_const(16))] + _buf_pre_facts(1, 2)
        h_regs = [_r_const(0) for _ in range(16)]
        h_regs[0], h_regs[1], h_regs[8], h_regs[9] = _r_var(1), _r_var(2), _r_var(3), _r_var(4)
        h_facts = list(pre) + [
            _r_ge(_r_var(4), _r_const(0)), _r_sub(_r_var(2), _r_var(4)),
            _r_ge(_r_var(3), _r_const(0)), _r_sub(_r_scale(_r_var(4), 255), _r_var(3)),
        ]
        def _sub_arm(is_back, regs, nv):
            return {1: _r_var(1), 2: _r_var(2),
                    3: _r_const(0) if not is_back else list(regs[8]),
                    4: _r_const(0) if not is_back else list(regs[9])}
        fn_spec = {
            "sym_name": "hl_mem_sum", "n_args": 2, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 4080,
            "clobber_mask": _m(0, 8, 9, 12, 13),
            "init_pub_mask": _m(0, 1), "ret_pub_req": 1,
            "bufs": [(1, 2, 1)], "ldrb_buf_idx": {10: 0},
            "places": {4: {
                "regs": h_regs, "facts": h_facts, "rv": _m(0, 1, 8, 9), "fm": 0,
                "pub_mask": _m(0, 1, 8, 9), "n_vars": 16,
                "measure": _r_sub(_r_var(2), _r_var(4)), "subst": _sub_arm,
            }},
        }
    else:
        # x86_64: r1=buf(v2), r2=n(v3); loop at pc=2: r6=acc(v4), r5=i(v5)
        pre = [_r_ge(_r_var(3), _r_const(0)), _r_le(_r_var(3), _r_const(16))] + _buf_pre_facts(2, 3)
        h_regs = [_r_const(0) for _ in range(16)]
        h_regs[1], h_regs[2], h_regs[6], h_regs[5] = _r_var(2), _r_var(3), _r_var(4), _r_var(5)
        h_facts = list(pre) + [
            _r_ge(_r_var(5), _r_const(0)), _r_sub(_r_var(3), _r_var(5)),
            _r_ge(_r_var(4), _r_const(0)), _r_sub(_r_scale(_r_var(5), 255), _r_var(4)),
        ]
        def _sub_x86(is_back, regs, nv):
            return {2: _r_var(2), 3: _r_var(3),
                    4: _r_const(0) if not is_back else list(regs[6]),
                    5: _r_const(0) if not is_back else list(regs[5])}
        fn_spec = {
            "sym_name": "hl_mem_sum", "n_args": 2, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 4080,
            "clobber_mask": _m(0, 5, 6, 7, 8),
            "init_pub_mask": _m(1, 2), "ret_pub_req": 1,
            "bufs": [(2, 3, 1)], "ldrb_buf_idx": {5: 0},
            "places": {2: {
                "regs": h_regs, "facts": h_facts, "rv": _m(1, 2, 5, 6), "fm": 0,
                "pub_mask": _m(1, 2, 5, 6), "n_vars": 16,
                "measure": _r_sub(_r_var(3), _r_var(5)), "subst": _sub_x86,
            }},
        }
    bundle, certs, tbuf, meta = build_stage16_module_bundle(elf, [fn_spec], is_x86)
    proof = pack_stage16_proof_container(bundle, certs, tbuf)
    expect = build_expected_contract16(
        is_x86, "hl_mem_sum", fn_spec["n_args"], fn_spec["clobber_mask"],
        fn_spec["init_pub_mask"], fn_spec["ret_pub_req"], fn_spec["bufs"],
        1, 0, 4080, None, fn_spec["pre_facts"],
    )
    return elf, bundle, certs, tbuf, proof, expect, meta


def _build_multi_fn_ct_subject(is_x86, tmpdir):
    """Real compiled 2-fn module (`callee_add_ct` + `caller_dbl_ct`) exercising `OP_CALL` + `call_pub_ok16`."""
    arch = "x86_64" if is_x86 else "arm64"
    elf, syms = _compile_multi_elf(MULTI_CT_SRC, ["callee_add_ct", "caller_dbl_ct"], "caller_dbl_ct", arch, tmpdir)
    s0, s1 = syms[0], syms[1]
    if is_x86 == 0:
        pre = [_r_ge(_r_var(1), _r_const(0)), _r_le(_r_var(1), _r_const(1000)),
               _r_ge(_r_var(2), _r_const(0)), _r_le(_r_var(2), _r_const(1000))]
        w_add = _r_add(_r_var(1), _r_var(2))
        w_dbl = _r_add(w_add, w_add)
        specs = [
            {"sym_name": s0, "n_args": 2, "pre_facts": pre, "want_row": w_add,
             "clobber_mask": _m(0, 2, 3, 4, 5, 6, 7, 8, 9), "init_pub_mask": _m(0, 1), "ret_pub_req": 1},
            {"sym_name": s1, "n_args": 2, "pre_facts": pre, "want_row": w_dbl,
             "clobber_mask": _m(0, 2, 3, 4, 5, 6, 7, 8, 9), "init_pub_mask": _m(0, 1), "ret_pub_req": 1},
        ]
    else:
        pre = [_r_ge(_r_var(2), _r_const(0)), _r_le(_r_var(2), _r_const(1000)),
               _r_ge(_r_var(3), _r_const(0)), _r_le(_r_var(3), _r_const(1000))]
        w_add = _r_add(_r_var(2), _r_var(3))
        w_dbl = _r_add(w_add, w_add)
        specs = [
            {"sym_name": s0, "n_args": 2, "pre_facts": pre, "want_row": w_add,
             "clobber_mask": _m(0, 3, 4, 5, 6, 7, 8), "init_pub_mask": _m(1, 2), "ret_pub_req": 1},
            {"sym_name": s1, "n_args": 2, "pre_facts": pre, "want_row": w_dbl,
             "clobber_mask": _m(0, 3, 4, 5, 6, 7, 8), "init_pub_mask": _m(1, 2), "ret_pub_req": 1},
        ]
    bundle, certs, tbuf, meta = build_stage16_module_bundle(elf, specs, is_x86)
    proof = pack_stage16_proof_container(bundle, certs, tbuf)
    expect = build_expected_contract16(
        is_x86, s1, 2, specs[1]["clobber_mask"],
        specs[1]["init_pub_mask"], 1, [], 0, 0, 0, specs[1]["want_row"], pre,
    )
    return elf, bundle, certs, tbuf, proof, expect, meta


def _build_leaky_branch_adversarial(is_x86, tmpdir):
    """Real compiled `leaky_bytes_eq` (data-dependent branch on kept-out-of-trace bytes)."""
    sp = os.path.join(tmpdir, f"leaky_branch_{is_x86}.ode")
    with open(sp, "w", encoding="utf-8") as f:
        f.write(LEAKY_BRANCH_SRC)
    elf = _compile_single_elf(sp, "leaky_bytes_eq", is_x86)
    parsed = ode_audit.parse_elf64(elf)
    tsec = parsed["by_name"][".text"][0]
    code = elf[tsec["offset"]:tsec["offset"] + tsec["size"]]
    insns, _ = (_decode_x86_fn_s16 if is_x86 else _decode_arm64_fn_s16)(code, 0, {}, {})
    ldrb_pcs = [pc for pc, ins in enumerate(insns) if ins[0] == OP_LDRB_MEM]
    cmp_pcs = [pc for pc, ins in enumerate(insns) if ins[0] == 8]
    assert len(ldrb_pcs) == 2 and len(cmp_pcs) >= 2
    loop_pc = cmp_pcs[0] - (1 if is_x86 == 0 else 0)
    if is_x86 == 0:
        i_reg = insns[cmp_pcs[0]][1]
        pre = [_r_ge(_r_var(3), _r_const(0)), _r_le(_r_var(3), _r_const(64))] + _buf_pre_facts(1, 3) + _buf_pre_facts(2, 3)
        h_regs = [_r_const(0) for _ in range(16)]
        h_regs[0], h_regs[1], h_regs[2], h_regs[i_reg] = _r_var(1), _r_var(2), _r_var(3), _r_var(4)
        h_facts = list(pre) + [_r_ge(_r_var(4), _r_const(0)), _r_sub(_r_var(3), _r_var(4))]
        fn_spec = {
            "sym_name": "leaky_bytes_eq", "n_args": 3, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 1,
            "clobber_mask": _m(0, 8, 9, 10, 12),
            "init_pub_mask": _m(0, 1, 2), "ret_pub_req": 0,
            "bufs": [(1, 3, 0), (2, 3, 0)],
            "ldrb_buf_idx": {ldrb_pcs[0]: 0, ldrb_pcs[1]: 1},
            "places": {loop_pc: {
                "regs": h_regs, "facts": h_facts, "rv": _m(0, 1, 2, i_reg), "fm": 0,
                "pub_mask": _m(0, 1, 2, i_reg), "n_vars": 16,
                "measure": _r_sub(_r_var(3), _r_var(4)),
                "subst": lambda back, r, nv, ir=i_reg: {1: _r_var(1), 2: _r_var(2), 3: _r_var(3),
                                                        4: _r_const(0) if not back else list(r[ir])},
            }},
        }
    else:
        i_reg = insns[cmp_pcs[0]][1]
        pre = [_r_ge(_r_var(4), _r_const(0)), _r_le(_r_var(4), _r_const(64))] + _buf_pre_facts(2, 4) + _buf_pre_facts(3, 4)
        h_regs = [_r_const(0) for _ in range(16)]
        h_regs[1], h_regs[2], h_regs[3], h_regs[i_reg] = _r_var(2), _r_var(3), _r_var(4), _r_var(5)
        h_facts = list(pre) + [_r_ge(_r_var(5), _r_const(0)), _r_sub(_r_var(4), _r_var(5))]
        fn_spec = {
            "sym_name": "leaky_bytes_eq", "n_args": 3, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 1,
            "clobber_mask": _m(0, 4, 5, 6, 7, 8),
            "init_pub_mask": _m(1, 2, 3), "ret_pub_req": 0,
            "bufs": [(2, 4, 0), (3, 4, 0)],
            "ldrb_buf_idx": {ldrb_pcs[0]: 0, ldrb_pcs[1]: 1},
            "places": {loop_pc: {
                "regs": h_regs, "facts": h_facts, "rv": _m(1, 2, 3, i_reg), "fm": 0,
                "pub_mask": _m(1, 2, 3, i_reg), "n_vars": 16,
                "measure": _r_sub(_r_var(4), _r_var(5)),
                "subst": lambda back, r, nv, ir=i_reg: {2: _r_var(2), 3: _r_var(3), 4: _r_var(4),
                                                        5: _r_const(0) if not back else list(r[ir])},
            }},
        }
    bundle, certs, tbuf, _ = build_stage16_module_bundle(elf, [fn_spec], is_x86)
    proof = pack_stage16_proof_container(bundle, certs, tbuf)
    expect = build_expected_contract16(
        is_x86, "leaky_bytes_eq", 3, fn_spec["clobber_mask"],
        fn_spec["init_pub_mask"], 0, fn_spec["bufs"], 1, 0, 1, None, pre,
    )
    return elf, proof, expect


def _build_leaky_addr_adversarial(is_x86, tmpdir):
    """Real compiled `leaky_sbox` (memory-address dependence on kept-out-of-trace `key[0]`)."""
    sp = os.path.join(tmpdir, f"leaky_sbox_{is_x86}.ode")
    with open(sp, "w", encoding="utf-8") as f:
        f.write(LEAKY_ADDR_SRC)
    elf = _compile_single_elf(sp, "leaky_sbox", is_x86)
    parsed = ode_audit.parse_elf64(elf)
    tsec = parsed["by_name"][".text"][0]
    code = elf[tsec["offset"]:tsec["offset"] + tsec["size"]]
    insns, _ = (_decode_x86_fn_s16 if is_x86 else _decode_arm64_fn_s16)(code, 0, {}, {})
    ldrb_pcs = [pc for pc, ins in enumerate(insns) if ins[0] == OP_LDRB_MEM]
    assert len(ldrb_pcs) == 2
    if is_x86 == 0:
        pre = ([_r_ge(_r_var(2), _r_const(256)), _r_le(_r_var(2), _r_const(4096)),
                _r_ge(_r_var(4), _r_const(1)), _r_le(_r_var(4), _r_const(64))]
               + _buf_pre_facts(1, 2) + _buf_pre_facts(3, 4))
        bufs = [(1, 2, 1), (3, 4, 0)]  # tbl may show in trace (1), key kept out of trace (0)
        fn_spec = {
            "sym_name": "leaky_sbox", "n_args": 4, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 255,
            "clobber_mask": _m(0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13),
            "init_pub_mask": _m(0, 1, 2, 3), "ret_pub_req": 0,
            "bufs": bufs, "ldrb_buf_idx": {ldrb_pcs[0]: 1, ldrb_pcs[1]: 0},
        }
    else:
        pre = ([_r_ge(_r_var(3), _r_const(256)), _r_le(_r_var(3), _r_const(4096)),
                _r_ge(_r_var(5), _r_const(1)), _r_le(_r_var(5), _r_const(64))]
               + _buf_pre_facts(2, 3) + _buf_pre_facts(4, 5))
        bufs = [(2, 3, 1), (4, 5, 0)]
        fn_spec = {
            "sym_name": "leaky_sbox", "n_args": 4, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 255,
            "clobber_mask": _m(0, 5, 6, 7, 8, 9, 10),
            "init_pub_mask": _m(1, 2, 3, 4), "ret_pub_req": 0,
            "bufs": bufs, "ldrb_buf_idx": {ldrb_pcs[0]: 1, ldrb_pcs[1]: 0},
        }
    bundle, certs, tbuf, _ = build_stage16_module_bundle(elf, [fn_spec], is_x86)
    proof = pack_stage16_proof_container(bundle, certs, tbuf)
    expect = build_expected_contract16(
        is_x86, "leaky_sbox", 4, fn_spec["clobber_mask"],
        fn_spec["init_pub_mask"], 0, bufs, 1, 0, 255, None, pre,
    )
    return elf, proof, expect


OOB_READ_SRC = """\
fn oob_read(a: n bytes, n: number) -> u64
    requires n >= 1, n <= 64
    returns 0 below 256
    trace depends on a, n
{
    let x: u64 := a[n - 1]
    return x
}
"""

CALL_BUF_CALLEE_SRC = """\
fn buf_reader(a: n bytes, n: number) -> u64
    requires n >= 1, n <= 64
    returns n
    trace depends on a, n
{
    let x: u64 := a[0]
    let y: u64 := x + 0
    return n
}

fn call_buf_reader(a: n bytes, n: number) -> u64
    requires n >= 1, n <= 64
    returns n + 1
    trace depends on a, n
{
    let r: u64 := buf_reader(a, n)
    return r + 1
}
"""


def _build_oob_one_past_end_pair(is_x86, tmpdir):
    """Paired positive control (`a[n - 1]`, PASSES=1) vs exact 1-past-end OOB (`a[n]`, REJECTED=0)."""
    sp = os.path.join(tmpdir, f"oob_read_{is_x86}.ode")
    with open(sp, "w", encoding="utf-8") as f:
        f.write(OOB_READ_SRC)
    elf_ok = _compile_single_elf(sp, "oob_read", is_x86)
    elf = bytearray(elf_ok)
    parsed = ode_audit.parse_elf64(elf_ok)
    tsec = parsed["by_name"][".text"][0]
    toff, tsz = tsec["offset"], tsec["size"]
    code = bytes(elf[toff:toff + tsz])
    # Replace `- 1` immediate with `- 0` so the native binary genuinely loads `a[n]` (exact 1 byte past end!).
    if is_x86 == 0:
        patched = False
        for off in range(0, tsz, 4):
            w = struct.unpack_from("<I", code, off)[0]
            if (w >> 22) == 0x344 and ((w >> 10) & 0xFFF) == 1:  # sub xD, xN, #1
                struct.pack_into("<I", elf, toff + off, (w & ~0x3FFC00))
                patched = True
                break
        assert patched, "arm64 sub #1 not found"
    else:
        patched = False
        for off in range(0, tsz - 3):
            if code[off] in (0x48, 0x49) and code[off + 1] == 0x83 and (code[off + 2] & 0xF8) == 0xE8 and code[off + 3] == 1:
                elf[toff + off + 3] = 0
                patched = True
                break
        assert patched, "x86 sub 1 not found"
    elf_oob = bytes(elf)
    insns, _ = (_decode_x86_fn_s16 if is_x86 else _decode_arm64_fn_s16)(code, 0, {}, {})
    ldrb_pcs = [pc for pc, ins in enumerate(insns) if ins[0] == OP_LDRB_MEM]
    assert len(ldrb_pcs) == 1
    if is_x86 == 0:
        pre = [_r_ge(_r_var(2), _r_const(1)), _r_le(_r_var(2), _r_const(64))] + _buf_pre_facts(1, 2)
        base_spec = {
            "sym_name": "oob_read", "n_args": 2, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 255,
            "clobber_mask": _m(0, 8, 12),
            "init_pub_mask": _m(0, 1), "ret_pub_req": 0,
            "bufs": [(1, 2, 0)], "ldrb_buf_idx": {ldrb_pcs[0]: 0},
        }
    else:
        pre = [_r_ge(_r_var(3), _r_const(1)), _r_le(_r_var(3), _r_const(64))] + _buf_pre_facts(2, 3)
        base_spec = {
            "sym_name": "oob_read", "n_args": 2, "pre_facts": pre,
            "use_range_want": True, "want_lo": 0, "want_hi": 255,
            "clobber_mask": _m(0, 3, 4, 5, 6, 7, 8),
            "init_pub_mask": _m(1, 2), "ret_pub_req": 0,
            "bufs": [(2, 3, 0)], "ldrb_buf_idx": {ldrb_pcs[0]: 0},
        }
    expect = build_expected_contract16(
        is_x86, "oob_read", 2, base_spec["clobber_mask"],
        base_spec["init_pub_mask"], 0, base_spec["bufs"], 1, 0, 255, None, pre,
    )
    b_ok, c_ok, t_ok, _ = build_stage16_module_bundle(elf_ok, [base_spec], is_x86)
    b_ob, c_ob, t_ob, _ = build_stage16_module_bundle(elf_oob, [dict(base_spec, allow_dummy_oob=True)], is_x86)
    return (elf_ok, pack_stage16_proof_container(b_ok, c_ok, t_ok), expect), (elf_oob, pack_stage16_proof_container(b_ob, c_ob, t_ob), expect)


def _build_call_buf_callee_pair(is_x86, tmpdir):
    """Real compiled `buf_reader` (PASSES standalone!) + `call_buf_reader` calling it (REJECTED by CALL!)."""
    arch = "x86_64" if is_x86 else "arm64"
    sp = os.path.join(tmpdir, f"call_buf_{is_x86}.ode")
    with open(sp, "w", encoding="utf-8") as f:
        f.write(CALL_BUF_CALLEE_SRC)
    elf_solo = _compile_single_elf(sp, "buf_reader", is_x86)
    elf_pair, syms = _compile_multi_elf(CALL_BUF_CALLEE_SRC, ["buf_reader", "call_buf_reader"], "call_buf_reader", arch, tmpdir)
    s0, s1 = syms[0], syms[1]
    parsed = ode_audit.parse_elf64(elf_solo)
    tsec = parsed["by_name"][".text"][0]
    insns, _ = (_decode_x86_fn_s16 if is_x86 else _decode_arm64_fn_s16)(elf_solo[tsec["offset"]:tsec["offset"] + tsec["size"]], 0, {}, {})
    ldrb_pcs = [pc for pc, ins in enumerate(insns) if ins[0] == OP_LDRB_MEM]
    assert len(ldrb_pcs) == 1
    if is_x86 == 0:
        pre = [_r_ge(_r_var(2), _r_const(1)), _r_le(_r_var(2), _r_const(64))] + _buf_pre_facts(1, 2)
        bl, ll, ipm, cm = 1, 2, _m(0, 1), _m(0, 2, 3, 4, 5, 6, 7, 8, 9)
    else:
        pre = [_r_ge(_r_var(3), _r_const(1)), _r_le(_r_var(3), _r_const(64))] + _buf_pre_facts(2, 3)
        bl, ll, ipm, cm = 2, 3, _m(1, 2), _m(0, 3, 4, 5, 6, 7, 8)
    f0_solo = {
        "sym_name": "buf_reader", "n_args": 2, "pre_facts": pre,
        "use_range_want": False, "want_row": _r_var(ll),
        "clobber_mask": cm, "init_pub_mask": ipm, "ret_pub_req": 1,
        "bufs": [(bl, ll, 1)], "ldrb_buf_idx": {ldrb_pcs[0]: 0},
    }
    f0_pair = dict(f0_solo, sym_name=s0)
    f1_pair = {
        "sym_name": s1, "n_args": 2, "pre_facts": pre,
        "use_range_want": False, "want_row": _r_add(_r_var(ll), _r_const(1)),
        "clobber_mask": cm, "init_pub_mask": ipm, "ret_pub_req": 1, "bufs": [],
    }
    b0, c0, t0, _ = build_stage16_module_bundle(elf_solo, [f0_solo], is_x86)
    p0 = pack_stage16_proof_container(b0, c0, t0)
    x0 = build_expected_contract16(is_x86, "buf_reader", 2, cm, ipm, 1, f0_solo["bufs"], 0, 0, 0, _r_var(ll), pre)
    b1, c1, t1, _ = build_stage16_module_bundle(elf_pair, [f0_pair, f1_pair], is_x86)
    p1 = pack_stage16_proof_container(b1, c1, t1)
    x1 = build_expected_contract16(is_x86, s1, 2, cm, ipm, 1, [], 0, 0, 0, _r_add(_r_var(ll), _r_const(1)), pre)
    return (elf_solo, p0, x0), (elf_pair, p1, x1)


def _run_subject_buffer_oracle(ct_elf, sum_elf, tmpdir):
    """Independent real-silicon execution oracle for verified `ct_bytes_eq` and `hl_mem_sum`."""
    if not (IS_LINUX_X86 or IS_MAC_ARM):
        return "SKIP"
    drv_c = os.path.join(tmpdir, "subj16_oracle.c")
    drv_bin = os.path.join(tmpdir, "subj16_oracle")
    if IS_LINUX_X86:
        ct_o = os.path.join(tmpdir, "ct_bytes_eq.o")
        sm_o = os.path.join(tmpdir, "hl_mem_sum.o")
        with open(ct_o, "wb") as f: f.write(ct_elf)
        with open(sm_o, "wb") as f: f.write(sum_elf)
        hdr = (
            "#include <stdint.h>\n#include <stdio.h>\n"
            "extern uint64_t ct_bytes_eq(const uint8_t*, const uint8_t*, uint64_t);\n"
            "extern uint64_t hl_mem_sum(const uint8_t*, uint64_t);\n"
            "int main(void) {\n"
        )
        tail = "  printf(\"SUBJECT16_ORACLE_OK 9/9\\n\"); return 0;\n}\n"
        link_cmd = ["cc", "-O2", drv_c, ct_o, sm_o, "-o", drv_bin]
    else:
        ct_code = ode_audit.parse_elf64(ct_elf)["by_name"][".text"][0]["body"]
        sm_code = ode_audit.parse_elf64(sum_elf)["by_name"][".text"][0]["body"]
        ct_bin = os.path.join(tmpdir, "ct.bin")
        sm_bin = os.path.join(tmpdir, "sm.bin")
        with open(ct_bin, "wb") as f: f.write(ct_code)
        with open(sm_bin, "wb") as f: f.write(sm_code)
        hdr = (
            "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n"
            "#include <sys/mman.h>\n#include <pthread.h>\n#include <libkern/OSCacheControl.h>\n"
            "typedef uint64_t (*ct_fn)(const uint8_t*, const uint8_t*, uint64_t);\n"
            "typedef uint64_t (*sm_fn)(const uint8_t*, uint64_t);\n"
            "static void *load_jit(const char *p, size_t n) {\n"
            "  FILE *f = fopen(p, \"rb\"); if (!f) exit(2);\n"
            "  void *tmp = malloc(n); if (fread(tmp, 1, n, f) != n) exit(3); fclose(f);\n"
            "  void *m = mmap(NULL, 4096, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);\n"
            "  if (m == MAP_FAILED) exit(4);\n"
            "  pthread_jit_write_protect_np(0); memcpy(m, tmp, n); pthread_jit_write_protect_np(1);\n"
            "  sys_icache_invalidate(m, n); free(tmp); return m;\n}\n"
            "int main(void) {\n"
            f"  ct_fn ct_bytes_eq = (ct_fn)load_jit(\"{ct_bin}\", {len(ct_code)});\n"
            f"  sm_fn hl_mem_sum = (sm_fn)load_jit(\"{sm_bin}\", {len(sm_code)});\n"
        )
        tail = "  printf(\"SUBJECT16_ORACLE_OK 9/9\\n\"); return 0;\n}\n"
        link_cmd = ["cc", "-O2", drv_c, "-o", drv_bin]
    body = """\
  uint8_t a[64], b[64];
  for (int i = 0; i < 64; i++) { a[i] = (uint8_t)(i * 3 + 7); b[i] = a[i]; }
  if (ct_bytes_eq(a, b, 0) != 1) return 10;
  if (ct_bytes_eq(a, b, 32) != 1) return 11;
  if (ct_bytes_eq(a, b, 64) != 1) return 12;
  b[0] ^= 1; if (ct_bytes_eq(a, b, 64) != 0) return 13; b[0] ^= 1;
  b[63] ^= 0x80; if (ct_bytes_eq(a, b, 64) != 0) return 14; b[63] ^= 0x80;
  uint8_t s[16] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,255};
  if (hl_mem_sum(s, 0) != 0) return 15;
  if (hl_mem_sum(s, 1) != 1) return 16;
  if (hl_mem_sum(s, 15) != 120) return 17;
  if (hl_mem_sum(s, 16) != 375) return 18;
"""
    with open(drv_c, "w", encoding="utf-8") as f:
        f.write(hdr + body + tail)
    rc = subprocess.run(link_cmd, capture_output=True, text=True)
    if rc.returncode != 0:
        raise AssertionError(f"subject16 compile failed:\n{rc.stdout}\n{rc.stderr}")
    rr = subprocess.run([drv_bin], capture_output=True, text=True)
    if rr.returncode != 0:
        raise AssertionError(f"subject16 oracle failed (rc={rr.returncode}):\n{rr.stdout}\n{rr.stderr}")
    return rr.stdout.strip()


def _patch_u32(buf, off, val):
    b = bytearray(buf)
    struct.pack_into("<I", b, off, val)
    return bytes(b)


class TestVerifierStage16(unittest.TestCase):
    def test_stage16_ct_mem_dual_isa_end_to_end(self):
        src_path = os.path.join(VER, "verifier_stage16.ode")
        with tempfile.TemporaryDirectory(prefix="ode_stage16_") as d:
            jobs = [
                (src_path, "x86_64", os.path.join(d, "s16_x86_64.o"), os.path.join(d, "s16_x86_64.proof")),
                (src_path, "arm64", os.path.join(d, "s16_arm64.o"), os.path.join(d, "s16_arm64.proof")),
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                results = list(pool.map(_pack_stage16_arch, jobs))

            objs, syms, covs = {}, {}, {}
            for arch, obj, res in results:
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertEqual(res["contract_b32"], EXPECTED_STAGE16_CONTRACT)
                self.assertEqual(res["coverage"]["hooks"], 0)
                self.assertEqual(res["coverage"]["undef_symbols"], 0)
                self.assertEqual(res["coverage"]["extra_exec_sections"], 0)
                objs[arch] = obj
                syms[arch] = res["symbol"]
                covs[arch] = res["coverage"]
            self.assertEqual(syms["x86_64"], syms["arm64"])
            print(
                f"stage16_pack: x86_64={covs['x86_64']['functions']} fns / "
                f"{covs['x86_64']['instructions']} insns ({covs['x86_64']['code_bytes']} B), "
                f"arm64={covs['arm64']['functions']} fns / "
                f"{covs['arm64']['instructions']} insns ({covs['arm64']['code_bytes']} B), "
                f"contract={EXPECTED_STAGE16_CONTRACT}",
                file=sys.stderr,
            )

            cases = []  # (label, elf_bytes, proof_bytes, expect_bytes, want_ret)

            # ---- 1. Positive real compiled ELF64 `.o` subjects (BOTH ISAs = 6/6) ----
            ct_a = _build_ct_bytes_eq_subject(0)
            ct_x = _build_ct_bytes_eq_subject(1)
            sm_a = _build_hl_mem_sum_subject(0, d)
            sm_x = _build_hl_mem_sum_subject(1, d)
            mc_a = _build_multi_fn_ct_subject(0, d)
            mc_x = _build_multi_fn_ct_subject(1, d)

            cases.append(("pos1_ct_bytes_eq_arm64", ct_a[0], ct_a[4], ct_a[5], 1))
            cases.append(("pos2_ct_bytes_eq_x86_64", ct_x[0], ct_x[4], ct_x[5], 1))
            cases.append(("pos3_hl_mem_sum_arm64", sm_a[0], sm_a[4], sm_a[5], 1))
            cases.append(("pos4_hl_mem_sum_x86_64_lea", sm_x[0], sm_x[4], sm_x[5], 1))
            cases.append(("pos5_multi_fn_ct_arm64", mc_a[0], mc_a[4], mc_a[5], 1))
            cases.append(("pos6_multi_fn_ct_x86_64", mc_x[0], mc_x[4], mc_x[5], 1))

            # ---- 2. Real compiled adversarial binaries (branch, addr, exact OOB 1-past-end, CALL buf-callee) ----
            for tag, ix in (("arm64", 0), ("x86_64", 1)):
                e_lb, p_lb, x_lb = _build_leaky_branch_adversarial(ix, d)
                cases.append((f"atk_real_leaky_branch_{tag}", e_lb, p_lb, x_lb, 0))
                e_la, p_la, x_la = _build_leaky_addr_adversarial(ix, d)
                cases.append((f"atk_real_leaky_addr_{tag}", e_la, p_la, x_la, 0))
                ok_oob, bad_oob = _build_oob_one_past_end_pair(ix, d)
                cases.append((f"pos_last_byte_read_{tag}", ok_oob[0], ok_oob[1], ok_oob[2], 1))
                cases.append((f"atk_real_oob_one_past_end_{tag}", bad_oob[0], bad_oob[1], bad_oob[2], 0))
                solo_c, pair_c = _build_call_buf_callee_pair(ix, d)
                # Positive control: callee `buf_reader` PASSES on its own!
                cases.append((f"pos_buf_reader_solo_{tag}", solo_c[0], solo_c[1], solo_c[2], 1))
                # Adversarial: caller calling `buf_reader` REJECTED by `v_cfg_call16_ct` (`c_n_bufs != 0`)!
                cases.append((f"atk_call_buf_callee_isolated_{tag}", pair_c[0], pair_c[1], pair_c[2], 0))

            # ---- Independent hand-written ExpectedContract16 manifest check ----
            x_ct_manual = build_expected_contract16(
                0, "ct_bytes_eq", 3, _m(0, 3, 4, 5, 6, 7, 8), _m(0, 1, 2), 0,
                [(1, 3, 0), (2, 3, 0)], 1, 0, 1, None,
                [_r_ge(_r_var(3), _r_const(0)), _r_le(_r_var(3), _r_const(64))]
                + _buf_pre_facts(1, 3) + _buf_pre_facts(2, 3),
            )
            self.assertEqual(ct_a[5], x_ct_manual)

            # ---- 3. Trace-independence & loop-laundering tampers on `ct_bytes_eq` ----
            e_ca, b_ca, c_ca, t_ca, p_ca, x_ca, m_ca = ct_a
            e_cx, b_cx, c_cx, t_cx, p_cx, x_cx, m_cx = ct_x
            st_off_ca = struct.unpack_from("<I", t_ca, 16 + 12)[0]
            st_off_cx = struct.unpack_from("<I", t_cx, 16 + 12)[0]

            # atk: widen pub_mask at loop header place (launder diff into trace!)
            h_si_ca = next(nd["si"] for nd in m_ca["fn_metas"][0]["nodes"] if nd["pc"] == 6 and nd["kind"] == 0)
            t_launder = _patch_u32(t_ca, st_off_ca + h_si_ca * 16, _m(0, 1, 2, 3, 4, 8))
            cases.append(("atk_place_trace_launder_arm64", e_ca, pack_stage16_proof_container(b_ca, c_ca, t_launder), x_ca, 0))

            # atk: claim ret_pub_req=1 on ct_bytes_eq (diff is kept out of trace!)
            t_retpub = _patch_u32(t_cx, 16 + 4, 1)
            x_retpub = _patch_u32(x_cx, 20, 1)
            cases.append(("atk_ret_pub_req_violated_x86", e_cx, pack_stage16_proof_container(b_cx, c_cx, t_retpub), x_retpub, 0))

            # atk: forge flags_pub=0 at JCC state on arm64
            jcc_si_ca = next(nd["si"] for nd in m_ca["fn_metas"][0]["nodes"] if nd["pc"] == 9)
            t_jcc = _patch_u32(t_ca, st_off_ca + jcc_si_ca * 16 + 4, 0)
            cases.append(("atk_jcc_flags_pub_zero_arm64", e_ca, pack_stage16_proof_container(b_ca, c_ca, t_jcc), x_ca, 0))

            # atk: forge AND_REG aux bound (0 -> invalid) on arm64
            and_si_ca = next(nd["si"] for nd in m_ca["fn_metas"][0]["nodes"] if nd["pc"] == 23)
            t_and = _patch_u32(t_ca, st_off_ca + and_si_ca * 16 + 12, 0)
            cases.append(("atk_and_reg_aux_zero_arm64", e_ca, pack_stage16_proof_container(b_ca, c_ca, t_and), x_ca, 0))

            # atk: forge SHR_IMM aux bound (600 > provable 511) on x86_64
            shr_si_cx = next(nd["si"] for nd in m_cx["fn_metas"][0]["nodes"] if nd["pc"] == 15)
            t_shr = _patch_u32(t_cx, st_off_cx + shr_si_cx * 16 + 12, 200)
            cases.append(("atk_shr_imm_bad_aux_x86", e_cx, pack_stage16_proof_container(b_cx, c_cx, t_shr), x_cx, 0))

            # atk: forge LDRB buf_idx out-of-range (>= n_bufs) on arm64
            ldr_si_ca = next(nd["si"] for nd in m_ca["fn_metas"][0]["nodes"] if nd["pc"] == 12)
            t_bi = _patch_u32(t_ca, st_off_ca + ldr_si_ca * 16 + 12, 2)
            cases.append(("atk_ldrb_buf_idx_oob_arm64", e_ca, pack_stage16_proof_container(b_ca, c_ca, t_bi), x_ca, 0))

            # atk: corrupt LDRB Farkas cert byte (breaks OOB proof!) on x86_64
            ldr_nd_cx = next(nd for nd in m_cx["fn_metas"][0]["nodes"] if nd["pc"] == 6)
            c_oob = bytearray(c_cx)
            c_oob[ldr_nd_cx["cert1"] + 516] ^= 0xFF
            cases.append(("atk_ldrb_forged_oob_cert_x86", e_cx, pack_stage16_proof_container(b_cx, bytes(c_oob), t_cx), x_cx, 0))

            # atk: OP_LEA_ADD pub_mask widening on hl_mem_sum x86_64
            e_sx, b_sx, c_sx, t_sx, p_sx, x_sx, m_sx = sm_x
            st_off_sx = struct.unpack_from("<I", t_sx, 16 + 12)[0]
            lea_si_sx = next(nd["si"] for nd in m_sx["fn_metas"][0]["nodes"] if nd["pc"] == 4)
            t_lea = _patch_u32(t_sx, st_off_sx + lea_si_sx * 16, _m(1, 2, 5, 6) & ~_m(5))
            cases.append(("atk_lea_pub_mismatch_x86", e_sx, pack_stage16_proof_container(b_sx, c_sx, t_lea), x_sx, 0))

            # atk: loop-place buffer-lane substitution reinterpretation (`subst[bl] = v1 + 1`)!
            pl_nd_ca = next(nd for nd in m_ca["fn_metas"][0]["nodes"] if nd["kind"] == 1)
            pl_subst_off = struct.unpack_from("<I", c_ca, pl_nd_ca["place_off"] + 20)[0]
            c_pl_buf = bytearray(c_ca)
            c_pl_buf[pl_subst_off] ^= 1  # mutate constant lane of subst[v1] (buffer base lane!)
            cases.append(("atk_place_buf_lane_subst_arm64", e_ca, pack_stage16_proof_container(b_ca, bytes(c_pl_buf), t_ca), x_ca, 0))

            # atk: loop-place `meas_row` uses out-of-scope lane 17 (`> hi_nv=16`) ONLY in meas_row!
            h_nd_ca = next(nd for nd in m_ca["fn_metas"][0]["nodes"] if nd["pc"] == 6 and nd["kind"] == 0)
            p_off_ca = struct.unpack_from("<I", b_ca, struct.unpack_from("<I", b_ca, 16)[0] + 20)[0]
            s_off_ca = struct.unpack_from("<I", b_ca, struct.unpack_from("<I", b_ca, 16)[0] + 28)[0]
            rows_off_ca = struct.unpack_from("<I", b_ca, p_off_ca + 24)[0]
            mr_idx_ca = struct.unpack_from("<I", b_ca, s_off_ca + h_nd_ca["si"] * 64 + 48)[0]
            assert mr_idx_ca != 0
            b_meas_oob = bytearray(b_ca)
            b_meas_oob[s_off_ca + rows_off_ca + mr_idx_ca * 512 + 17 * 16] = 1
            cases.append(("atk_place_meas_row_oob_lane_arm64", e_ca, pack_stage16_proof_container(bytes(b_meas_oob), c_ca, t_ca), x_ca, 0))

            # atk: `buf_pub=1` with kept-out-of-trace base lane (`ipm` clears bit 0 for bl=1) on arm64!
            e_sa, b_sa, c_sa, t_sa, p_sa, x_sa, _ = sm_a
            t_bpub = _patch_u32(t_sa, 16 + 0, _m(1))
            t_bpub = _patch_u32(t_bpub, struct.unpack_from("<I", t_sa, 16 + 12)[0], _m(1))
            x_bpub = _patch_u32(x_sa, 16, _m(1))
            cases.append(("atk_buf_pub_nonpub_base_arm64", e_sa, pack_stage16_proof_container(b_sa, c_sa, t_bpub), x_bpub, 0))

            # atk: duplicate buffer base lane (`bl0 == bl1 == 1`) in `ct_bytes_eq`!
            t_dupbl = bytearray(t_ca); struct.pack_into("<H", t_dupbl, 16 + 32 + 8, 1)
            x_dupbl = bytearray(x_ca); struct.pack_into("<H", x_dupbl, 64 + 8, 1)
            cases.append(("atk_dup_buf_base_lane_arm64", e_ca, pack_stage16_proof_container(b_ca, c_ca, bytes(t_dupbl)), bytes(x_dupbl), 0))

            # atk: AArch64 long & short IR instruction counts (`2*n_words + 1` and `2*n_words - 1`)!
            n_ins_ca = struct.unpack_from("<I", b_ca, p_off_ca)[0]
            cases.append(("atk_arm64_extra_ir_insn", e_ca, pack_stage16_proof_container(_patch_u32(b_ca, p_off_ca, n_ins_ca + 1), c_ca, t_ca), x_ca, 0))
            cases.append(("atk_arm64_short_ir_insn", e_ca, pack_stage16_proof_container(_patch_u32(b_ca, p_off_ca, n_ins_ca - 1), c_ca, t_ca), x_ca, 0))

            # atk: real `.rela.text` relocation tamper on `multi_fn_ct` x86_64!
            e_mx = mc_x[0]
            e_rel = bytearray(e_mx)
            rel_sec = ode_audit.parse_elf64(e_mx)["by_name"][".rela.text"][0]
            e_rel[rel_sec["offset"]] ^= 1  # corrupt r_offset of CALL relocation!
            cases.append(("atk_elf_rela_target_tamper_x86", bytes(e_rel), mc_x[4], mc_x[5], 0))

            # ---- 4. Multi-fn CALL trace-independence & range-want callee attacks ----
            e_mx, b_mx, c_mx, t_mx, p_mx, x_mx, m_mx = mc_x
            # atk: isolated range-mode callee (callee PASSES standalone with use_range_want=1, caller CALL rejects!)
            sp_mc = os.path.join(d, "multi_ct_solo_1.ode")
            with open(sp_mc, "w", encoding="utf-8") as f:
                f.write(MULTI_CT_SRC)
            elf_rng_solo = _compile_single_elf(sp_mc, "callee_add_ct", 1)
            pre_mc = [_r_ge(_r_var(2), _r_const(0)), _r_le(_r_var(2), _r_const(1000)),
                      _r_ge(_r_var(3), _r_const(0)), _r_le(_r_var(3), _r_const(1000))]
            w_add_x = _r_add(_r_var(2), _r_var(3))
            w_dbl_x = _r_add(w_add_x, w_add_x)
            f0_rng_solo = {
                "sym_name": "callee_add_ct", "n_args": 2, "pre_facts": pre_mc,
                "use_range_want": True, "want_lo": 0, "want_hi": 2000,
                "clobber_mask": _m(0, 4, 5, 6, 7, 8), "init_pub_mask": _m(1, 2), "ret_pub_req": 1, "bufs": [],
            }
            br0, cr0, tr0, _ = build_stage16_module_bundle(elf_rng_solo, [f0_rng_solo], 1)
            xr0 = build_expected_contract16(1, "callee_add_ct", 2, f0_rng_solo["clobber_mask"], _m(1, 2), 1, [], 1, 0, 2000, None, pre_mc)
            cases.append(("pos_range_callee_solo_x86", elf_rng_solo, pack_stage16_proof_container(br0, cr0, tr0), xr0, 1))
            s0_mc, s1_mc = "h0", "top"
            f0_rng = dict(f0_rng_solo, sym_name=s0_mc, want_row=w_add_x)
            f1_rng = {
                "sym_name": s1_mc, "n_args": 2, "pre_facts": pre_mc,
                "use_range_want": False, "want_row": w_dbl_x,
                "clobber_mask": _m(0, 4, 5, 6, 7, 8), "init_pub_mask": _m(1, 2), "ret_pub_req": 1, "bufs": [],
            }
            br1, cr1, tr1, _ = build_stage16_module_bundle(e_mx, [f0_rng, f1_rng], 1)
            cases.append(("atk_call_range_want_callee_isolated_x86", e_mx, pack_stage16_proof_container(br1, cr1, tr1), x_mx, 0))
            # atk: isolated missing callee in-trace arg (all caller predecessor trace states regenerated validly!)
            f0_ex = dict(f0_rng, use_range_want=False, want_row=w_add_x)
            f1_lo = dict(f1_rng, init_pub_mask=_m(1), ret_pub_req=0)
            bl1, cl1, tl1, _ = build_stage16_module_bundle(e_mx, [f0_ex, f1_lo], 1)
            xl1 = build_expected_contract16(1, s1_mc, 2, f1_lo["clobber_mask"], _m(1), 0, [], 0, 0, 0, w_dbl_x, pre_mc)
            cases.append(("atk_call_missing_callee_pub_arg_isolated_x86", e_mx, pack_stage16_proof_container(bl1, cl1, tl1), xl1, 0))

            # ---- 5. ExpectedContract16 binding attacks ----
            cases.append(("atk_expect_bad_magic", e_ca, p_ca, _patch_u32(x_ca, 0, 0xDEADBEEF), 0))
            cases.append(("atk_expect_wrong_arch", e_ca, p_ca, _patch_u32(x_ca, 4, 1), 0))
            cases.append(("atk_expect_wrong_init_pub_mask", e_ca, p_ca, _patch_u32(x_ca, 16, _m(0, 1)), 0))
            cases.append(("atk_expect_wrong_ret_pub_req", e_ca, p_ca, _patch_u32(x_ca, 20, 1), 0))
            cases.append(("atk_expect_wrong_buf_pub_flag", e_ca, p_ca, _patch_u32(x_ca, 64 + 4, 1), 0))
            cases.append(("atk_expect_wrong_want_hi", e_ca, p_ca, _patch_u32(x_ca, 36, 0), 0))
            cases.append(("atk_expect_wrong_max_clob", e_ca, p_ca, _patch_u32(x_ca, 12, _m(0)), 0))
            x_bad_nm = bytearray(x_ca); x_bad_nm[96] ^= 1
            cases.append(("atk_expect_wrong_sym_name", e_ca, p_ca, bytes(x_bad_nm), 0))
            # atk: mutate exact `want_row` in ExpectedContract16 on `multi_fn_ct` x86_64 (`want_off` at +48)!
            x_bad_w = bytearray(mc_x[5])
            w_off_mx = struct.unpack_from("<I", mc_x[5], 48)[0]
            x_bad_w[w_off_mx] ^= 1
            cases.append(("atk_expect_wrong_exact_want_row_x86", mc_x[0], mc_x[4], bytes(x_bad_w), 0))
            # atk: mutate a `pre_fact` row in ExpectedContract16 on `ct_bytes_eq` arm64 (`pre_off` at +56)!
            x_bad_pre = bytearray(x_ca)
            pre_off_ca = struct.unpack_from("<I", x_ca, 56)[0]
            x_bad_pre[pre_off_ca] ^= 1
            cases.append(("atk_expect_wrong_pre_row_arm64", e_ca, p_ca, bytes(x_bad_pre), 0))

            # ---- 6. Container, tbuf magic, and raw ELF `.text` attacks ----
            cases.append(("atk_proof_truncated", e_cx, p_cx[:-8], x_cx, 0))
            cases.append(("atk_tbuf_bad_magic", e_cx, pack_stage16_proof_container(b_cx, c_cx, _patch_u32(t_cx, 0, 123)), x_cx, 0))
            e_flip = bytearray(e_cx)
            t_off_elf = ode_audit.parse_elf64(e_cx)["by_name"][".text"][0]["offset"]
            e_flip[t_off_elf + 4] ^= 0xFF
            cases.append(("atk_elf_text_byte_tamper_x86", bytes(e_flip), p_cx, x_cx, 0))

            # ---- Execute ALL cases natively on real host silicon! ----
            if IS_LINUX_X86 or IS_MAC_ARM:
                host_arch = "x86_64" if IS_LINUX_X86 else "arm64"
                _run_native_cases(objs[host_arch], syms[host_arch], cases, d)
                n_pos = sum(1 for c in cases if c[4] == 1)
                print(
                    f"stage16_native ({host_arch}): {len(cases)}/{len(cases)} cases OK "
                    f"({n_pos} positive real ELF64 + {len(cases) - n_pos} adversarial)",
                    file=sys.stderr,
                )
                # ---- Independent real-silicon subject execution oracle ----
                host_ct = ct_x[0] if IS_LINUX_X86 else ct_a[0]
                host_sm = sm_x[0] if IS_LINUX_X86 else sm_a[0]
                oracle_out = _run_subject_buffer_oracle(host_ct, host_sm, d)
                self.assertIn("SUBJECT16_ORACLE_OK 9/9", oracle_out)
                print(f"stage16_subject_oracle ({host_arch}): {oracle_out}", file=sys.stderr)
            else:
                self.skipTest(f"native execution requires Linux x86-64 or macOS arm64 (got {platform.system()}/{platform.machine()})")


if __name__ == "__main__":
    unittest.main()



