#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 13 (`examples/verifier/verifier_stage13.ode`).

Verifies the unified dual-ISA (AArch64 + x86-64) raw ELF64 `.o` looping-CFG and
well-founded termination verifier in 100% pure portable High-Level Ode
(`v_verify_cfg_elf64_dual`):
  1. Packs and dual-verifies (`odeverify` + `ode-verify2` = `shown`) on BOTH
     x86-64 and AArch64 with identical nameless contract ID
     `EXPECTED_STAGE13_CONTRACT` and 100% `.text` coverage (0 hooks, 0 undefs,
     `needs none`).
  2. Executes Stage 13 natively on real silicon (x86-64 Linux ELF or Apple
     Silicon AArch64 `MAP_JIT`):
       - 9 real compiled looping, diamond-join, and Farkas-register-equivalence
         (`cert_off != 0`) Ode C-ABI programs verified straight from verbatim
         raw ELF64 `.o` bytes across BOTH ISAs (`add_loop`, `double_loop`,
         `two_seq_loops`, `diamond_merge`, `reg_farkas_join`);
       - Partitioned dual-ISA self-verification of two decoder helper functions
         (`reg_of` on AArch64, `is_rex_ri_fn` on x86-64) sliced straight from
         Stage 13's OWN compiled `s13_arm64.o` and `s13_x86_64.o`;
       - 30 adversarial tests covering Audit-26 Critical #1 (AArch64 flag
         provenance fabrication & byte-identical row-index swap), Critical #2
         (out-of-scope `want_row` and trailing entry precondition), Critical #3
         (read-before-write non-argument AArch64 register forgery), termination,
         isolated same-PC cross-frame back-edge, Stage-6 `w_b == 2` substitution
         weights, asymmetric `cert_off != 0` half-cert drops, isolated global
         `frame_id <= si`, normal & arrival reserved words (`+56`/`+60`),
         measure-row bounds, and raw `.text` + ELF tampering on BOTH x86-64 and
         AArch64 (all 30 must return 0).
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

for p in (HERE, LANG, KCHECK):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_tool
from test_verifier_stage9 import (
    ARM64_RET,
    DEAD,
    _build_farkas_cert,
    _decode_arm64_word_py,
    _enc_row95,
    _r_add,
    _r_const,
    _r_neg,
    _r_sub,
    _r_var,
)
from test_verifier_stage10 import (
    _compile_arm64_elf,
    _locate_elf_sym,
)
from test_verifier_stage11 import (
    _compile_x86_elf,
    _decode_x86_stream_to_s8,
    _locate_elf_sym_bytes,
    _r_eq,
    _r_rng,
    build_stage11_bundle,
)

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARM_MACHINE = platform.machine() in ("arm64", "aarch64")
IS_MAC_ARM = platform.system() == "Darwin" and ARM_MACHINE

EXPECTED_STAGE13_CONTRACT = "7majnaeop2mcvxbsjkyva7ml62koxszykukf5wgihp73ovuidpkq"


def _r_scale(vec, k):
    return [x * k for x in vec]


def _r_ge(lhs, rhs):
    return _r_sub(lhs, rhs)


def _r_le(lhs, rhs):
    return _r_sub(rhs, lhs)


def _pack_stage13_arch(args):
    src_path, arch, obj, prf = args
    cache_dir = os.environ.get("ODE_STAGE13_PREBUILT_DIR")
    if cache_dir:
        tag = "x86_64" if arch == "x86_64" else "arm64"
        co = os.path.join(cache_dir, f"s13_{tag}.o")
        cp = os.path.join(cache_dir, f"s13_{tag}.proof")
        if os.path.isfile(co) and os.path.isfile(cp):
            shutil.copy2(co, obj)
            shutil.copy2(cp, prf)
            res = ode_audit.audit_binary(
                obj, proof_path=prf, expect_contract=EXPECTED_STAGE13_CONTRACT, verifier="both",
            )
            return arch, obj, res

    tool = os.path.join(LANG, "ode_tool.py")
    cmd = [
        sys.executable, tool, "pack", src_path,
        "--fn", "v_verify_cfg_elf64_dual",
        "--target", arch, "--c-abi",
        "--verifier", "both",
        "--store", VER, "--store", TASKS, "--store", os.path.join(ROOT, "std"),
        "--out", obj, "--proof", prf,
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"Stage 13 pack failed on {arch} (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_STAGE13_CONTRACT, verifier="both",
    )
    return arch, obj, res


# ---------------------------------------------------------------------------
# Stage 13 Looping-CFG & Diamond-Join Proof Builder (AArch64 + x86-64)
# ---------------------------------------------------------------------------

def _append_aligned(buf, data):
    while len(buf) % 16 != 0:
        buf.append(0)
    off = len(buf)
    buf.extend(data)
    return off


def _build_subst_item(src_vec, subst_vecs, n_vars, certs_buf):
    """Build exact Stage-6 step witness proving `out == sum_{k=0..n_vars} src[k] * subst[k]`."""
    for k in range(n_vars + 1, 32):
        assert src_vec[k] == 0, f"non-zero trailing lane {k} in {src_vec}"
    acc = [src_vec[0]] + [0] * 31
    sub_off = _append_aligned(certs_buf, _enc_row95(acc))
    step_offs = {}
    for k in range(1, n_vars + 1):
        c = src_vec[k]
        if c == 0:
            continue
        w = abs(c)
        assert w < (1 << 63)
        row1 = _r_neg(subst_vecs[k]) if c < 0 else list(subst_vecs[k])
        acc_next = [acc[m] + w * row1[m] for m in range(32)]
        step_base = len(certs_buf)
        certs_buf.extend(_enc_row95(acc))
        certs_buf.extend(_enc_row95(row1))
        certs_buf.extend(_enc_row95(acc_next))
        certs_buf.extend(struct.pack("<IIQQQ", 0, 1, 1, w, 1))
        step_offs[k] = step_base
        acc = acc_next
    out_off = _append_aligned(certs_buf, _enc_row95(acc))
    return sub_off, out_off, acc, step_offs


def _build_place_cert(
    si_regs, si_facts, hi_regs, hi_facts, hi_meas_vec,
    n_args, n_vars, subst_vecs, is_back, certs_buf, force_reg_farkas=False,
):
    """Build Stage-13 `PlaceCert` at `certs_buf` and return `(place_off, meta)`."""
    subst_bytes = bytearray()
    for k in range(1, n_vars + 1):
        subst_bytes.extend(_enc_row95(subst_vecs[k]))
    subst_off = _append_aligned(certs_buf, subst_bytes)

    items = []
    reg_certs = []
    inv_step_offs = []
    for r in range(8):
        sub_off, out_off, out_vec, _ = _build_subst_item(hi_regs[r], subst_vecs, n_vars, certs_buf)
        if out_vec == si_regs[r] and not force_reg_farkas:
            cert_off = 0
            c0 = c1 = 0
        else:
            g_lo = _r_sub(si_regs[r], out_vec); g_lo[0] -= 1
            g_hi = _r_sub(out_vec, si_regs[r]); g_hi[0] -= 1
            c0 = _append_aligned(certs_buf, _build_farkas_cert(si_facts, g_lo))
            c1 = _append_aligned(certs_buf, _build_farkas_cert(si_facts, g_hi))
            cert_off = _append_aligned(certs_buf, struct.pack("<II", c0, c1))
        items.append((sub_off, cert_off, out_off, 0))
        reg_certs.append((cert_off, c0, c1))

    for f_vec in hi_facts:
        sub_off, out_off, out_vec, step_offs = _build_subst_item(f_vec, subst_vecs, n_vars, certs_buf)
        goal = _r_neg(out_vec); goal[0] -= 1
        c_off = _append_aligned(certs_buf, _build_farkas_cert(si_facts, goal))
        items.append((sub_off, c_off, out_off, 0))
        inv_step_offs.append((sub_off, c_off, out_off, step_offs))

    ge0_c = 0
    dec_c = 0
    if is_back:
        assert hi_meas_vec is not None
        sub_off, out_off, sub_m, _ = _build_subst_item(hi_meas_vec, subst_vecs, n_vars, certs_buf)
        g_ge0 = _r_neg(sub_m); g_ge0[0] -= 1
        ge0_c = _append_aligned(certs_buf, _build_farkas_cert(si_facts, g_ge0))
        g_dec = _r_sub(sub_m, hi_meas_vec)
        dec_c = _append_aligned(certs_buf, _build_farkas_cert(si_facts, g_dec))
        items.append((sub_off, 0, out_off, 0))

    items_bytes = bytearray()
    for it in items:
        items_bytes.extend(struct.pack("<4I", *it))
    items_off = _append_aligned(certs_buf, items_bytes)
    place_off = _append_aligned(
        certs_buf,
        struct.pack("<8I", n_vars, len(hi_facts), 1 if is_back else 0, ge0_c, dec_c, subst_off, items_off, 0),
    )
    return place_off, {
        "place_off": place_off,
        "subst_off": subst_off,
        "items_off": items_off,
        "ge0_c": ge0_c,
        "dec_c": dec_c,
        "reg_certs": reg_certs,
        "inv_step_offs": inv_step_offs,
    }


def _jcc_guard_rows(cond, fa, fb, side):
    if cond == 0:
        if side == 0:
            r = _r_sub(fb, fa); r[0] -= 1; return [r], r
        r = _r_sub(fa, fb); return [r], r
    if cond == 1:
        if side == 0:
            r = _r_sub(fa, fb); return [r], r
        r = _r_sub(fb, fa); r[0] -= 1; return [r], r
    if cond == 2:
        if side == 0:
            r = _r_sub(fb, fa); return [r], r
        r = _r_sub(fa, fb); r[0] -= 1; return [r], r
    if cond == 3:
        if side == 0:
            r = _r_sub(fa, fb); r[0] -= 1; return [r], r
        r = _r_sub(fb, fa); return [r], r
    if (cond == 4 and side == 0) or (cond == 5 and side == 1):
        return [_r_sub(fa, fb), _r_sub(fb, fa)], ("eq", fa, fb)
    return [], ("ne", fa, fb)


def _try_dead_cert(facts, cond, fa, fb, side, certs_buf):
    _, spec = _jcc_guard_rows(cond, fa, fb, side)
    if isinstance(spec, list):
        try:
            c = _build_farkas_cert(facts, spec)
            return _append_aligned(certs_buf, c)
        except AssertionError:
            return None
    if spec[0] == "eq":
        for g in (_r_sub(fa, fb), _r_sub(fb, fa)):
            try:
                c = _build_farkas_cert(facts, g)
                return _append_aligned(certs_buf, c)
            except AssertionError:
                pass
        return None
    g1 = _r_sub(fb, fa); g1[0] -= 1
    g2 = _r_sub(fa, fb); g2[0] -= 1
    try:
        c1 = _append_aligned(certs_buf, _build_farkas_cert(facts, g1))
        c2 = _append_aligned(certs_buf, _build_farkas_cert(facts, g2))
        return _append_aligned(certs_buf, struct.pack("<II", c1, c2))
    except AssertionError:
        return None


def build_stage13_cfg_states(
    insns, n_args, pre_facts, want_row, places_spec, is_x86=False,
    init_regs_override=None, force_reg_farkas=False,
):
    """Build `(states_bytes, certs_bytes, meta)` for a looping/joining CFG program.

    Initializes all 8 entry registers to distinct fresh symbolic variables `v_1 .. v_8`
    matching Stage 13's `s8.v_entry_regs95(..., 8)` check.
    """
    U64_MAX = (1 << 64) - 1
    certs_buf = bytearray(16)
    row_pool = [_enc_row95(_r_const(0))]

    def add_rows(vecs):
        base = len(row_pool)
        for v in vecs:
            row_pool.append(_enc_row95(v))
        return base

    nodes = []
    place_hdr_idx = {}
    pending_arrivals = []

    def alloc_node(pc, regs, facts, flag_valid, flag_ab, frame_id, kind=0, meas_vec=None):
        si = len(nodes)
        reg_row = add_rows(regs)
        fact_row = add_rows(facts) if facts else 0
        flag_row = add_rows(flag_ab) if flag_valid else 0
        meas_row = add_rows([meas_vec]) if meas_vec is not None else 0
        nodes.append({
            "si": si, "pc": pc, "regs": [list(r) for r in regs], "facts": [list(f) for f in facts],
            "reg_row": reg_row, "fact_row": fact_row, "flag_row": flag_row,
            "flag_valid": flag_valid, "flag_ab": flag_ab,
            "succ0": 0, "succ1": 0, "cert0": 0, "cert1": 0,
            "kind": kind, "place_off": 0, "meas_row": meas_row, "meas_vec": meas_vec,
            "frame_id": frame_id,
        })
        return si

    def explore_from(si):
        nd = nodes[si]
        pc = nd["pc"]
        op, dst, src, imm = insns[pc]
        regs = nd["regs"]
        facts = nd["facts"]
        fv = nd["flag_valid"]
        fab = nd["flag_ab"]
        fid = nd["frame_id"]

        def make_next(next_pc, next_regs, next_facts, next_fv, next_fab, share_reg_row=None, share_fact_row=None):
            if next_pc in places_spec:
                arr_si = alloc_node(next_pc, next_regs, next_facts, next_fv, next_fab, fid, kind=1)
                if share_reg_row is not None:
                    nodes[arr_si]["reg_row"] = share_reg_row
                if share_fact_row is not None:
                    nodes[arr_si]["fact_row"] = share_fact_row
                if next_fv == 1 and fv == 1 and next_fab == fab:
                    nodes[arr_si]["flag_row"] = nd["flag_row"]
                pending_arrivals.append((arr_si, next_pc))
                return arr_si
            nxt_si = alloc_node(next_pc, next_regs, next_facts, next_fv, next_fab, fid, kind=0)
            if share_reg_row is not None:
                nodes[nxt_si]["reg_row"] = share_reg_row
            if share_fact_row is not None:
                nodes[nxt_si]["fact_row"] = share_fact_row
            if next_fv == 1 and fv == 1 and next_fab == fab:
                nodes[nxt_si]["flag_row"] = nd["flag_row"]
            explore_from(nxt_si)
            return nxt_si

        if op in (1, 2):
            nr = [list(r) for r in regs]
            nr[dst] = _r_const(imm) if op == 1 else list(regs[src])
            nd["succ0"] = make_next(pc + 1, nr, facts, fv, fab, share_fact_row=nd["fact_row"])
        elif op in (3, 4, 5, 6):
            nr = [list(r) for r in regs]
            if op == 3:
                out_v = _r_add(regs[dst], regs[src])
            elif op == 4:
                out_v = _r_add(regs[dst], _r_const(imm))
            elif op == 5:
                out_v = _r_sub(regs[dst], regs[src])
            else:
                out_v = _r_sub(regs[dst], _r_const(imm))
            nr[dst] = out_v
            g_lo = _r_neg(out_v); g_lo[0] -= 1
            g_hi = list(out_v); g_hi[0] -= (U64_MAX + 1)
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            next_fv = 0 if is_x86 else fv
            nd["succ0"] = make_next(pc + 1, nr, facts, next_fv, fab if next_fv else None, share_fact_row=nd["fact_row"])
        elif op in (8, 9):
            fa = list(regs[dst])
            fb = list(regs[src]) if op == 8 else _r_const(imm)
            nd["succ0"] = make_next(pc + 1, regs, facts, 1, (fa, fb), share_reg_row=nd["reg_row"], share_fact_row=nd["fact_row"])
        elif op == 10:
            assert fv == 1 and fab is not None
            fa, fb = fab
            c_dead0 = _try_dead_cert(facts, dst, fa, fb, 0, certs_buf)
            if c_dead0 is not None:
                nd["succ0"] = DEAD
                nd["cert0"] = c_dead0
            else:
                add0, _ = _jcc_guard_rows(dst, fa, fb, 0)
                f0 = facts + add0
                nd["succ0"] = make_next(imm, regs, f0, 0, None, share_reg_row=nd["reg_row"], share_fact_row=(nd["fact_row"] if not add0 else None))
            c_dead1 = _try_dead_cert(facts, dst, fa, fb, 1, certs_buf)
            if c_dead1 is not None:
                nd["succ1"] = DEAD
                nd["cert1"] = c_dead1
            else:
                add1, _ = _jcc_guard_rows(dst, fa, fb, 1)
                f1 = facts + add1
                nd["succ1"] = make_next(pc + 1, regs, f1, 0, None, share_reg_row=nd["reg_row"], share_fact_row=(nd["fact_row"] if not add1 else None))
        elif op == 11:
            nd["succ0"] = make_next(imm, regs, facts, fv, fab, share_reg_row=nd["reg_row"], share_fact_row=nd["fact_row"])
        elif op == 12:
            g_lo = _r_sub(want_row, regs[0]); g_lo[0] -= 1
            g_hi = _r_sub(regs[0], want_row); g_hi[0] -= 1
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
        else:
            raise AssertionError(f"op {op} at pc={pc} not handled by Stage 13 builder")

    init_regs = list(init_regs_override) if init_regs_override is not None else [_r_var(k + 1) for k in range(8)]
    alloc_node(0, init_regs, pre_facts, 0, None, frame_id=0, kind=0)
    explore_from(0)

    ordered_places = sorted(places_spec.keys(), key=lambda p: (places_spec[p].get("order", 0), p))
    for p_pc in ordered_places:
        ps = places_spec[p_pc]
        hi = len(nodes)
        place_hdr_idx[p_pc] = hi
        alloc_node(p_pc, ps["regs"], ps["facts"], 0, None, frame_id=hi, kind=0, meas_vec=ps.get("measure"))
        explore_from(hi)

    arrival_metas = []
    for arr_si, tgt_pc in pending_arrivals:
        hi = place_hdr_idx[tgt_pc]
        ps = places_spec[tgt_pc]
        arr_nd = nodes[arr_si]
        hi_nd = nodes[hi]
        is_back = (hi <= arr_si)
        subst_vecs = ps["subst_fn"](arr_nd["regs"], arr_nd["facts"], is_back)
        p_off, p_meta = _build_place_cert(
            arr_nd["regs"], arr_nd["facts"],
            hi_nd["regs"], hi_nd["facts"], hi_nd["meas_vec"],
            n_args, ps["n_vars"], subst_vecs, is_back, certs_buf,
            force_reg_farkas=force_reg_farkas,
        )
        arr_nd["succ0"] = hi
        arr_nd["place_off"] = p_off
        arrival_metas.append({
            "si": arr_si, "hi": hi, "pc": tgt_pc, "is_back": is_back, **p_meta,
        })

    n_states = len(nodes)
    assert n_states <= 256, f"too many states: {n_states}"
    rows_off = n_states * 64
    states_buf = bytearray(rows_off)
    for nd in nodes:
        struct.pack_into(
            "<16I", states_buf, nd["si"] * 64,
            nd["pc"], len(nd["facts"]), nd["reg_row"], nd["flag_row"], nd["fact_row"],
            nd["flag_valid"], nd["succ0"], nd["succ1"], nd["cert0"], nd["cert1"],
            nd["kind"], nd["place_off"], nd["meas_row"], nd["frame_id"], 0, 0,
        )
    for rb in row_pool:
        states_buf.extend(rb)
    return bytes(states_buf), bytes(certs_buf), {
        "n_states": n_states, "rows_off": rows_off,
        "place_hdr_idx": place_hdr_idx, "arrivals": arrival_metas, "nodes": nodes,
    }


def build_stage13_arm64_bundle(
    elf_bytes, sym_name, n_args, pre_facts, want_row, places_spec,
    loc=None, init_regs_override=None, force_reg_farkas=False,
):
    if loc is not None:
        ti, sti, si, snm, words = loc
    else:
        ti, sti, si, snm, words = _locate_elf_sym(elf_bytes, sym_name=sym_name)
    assert len(words) <= 64
    w64 = list(words) + [ARM64_RET] * (64 - len(words))
    insns = []
    for i, w in enumerate(w64):
        r0, r1 = _decode_arm64_word_py(w, i)
        insns.append(r0)
        insns.append(r1)
    sb, cb, smeta = build_stage13_cfg_states(
        insns, n_args, pre_facts, want_row, places_spec, is_x86=False,
        init_regs_override=init_regs_override, force_reg_farkas=force_reg_farkas,
    )
    want_off = 32 + 128 * 16
    pre_off = want_off + 512
    code_off = pre_off + len(pre_facts) * 512
    pb = bytearray(code_off + 256)
    struct.pack_into(
        "<8I", pb, 0,
        128, n_args, len(pre_facts), smeta["n_states"],
        want_off, pre_off, smeta["rows_off"], code_off,
    )
    for idx, rec in enumerate(insns):
        struct.pack_into("<4I", pb, 32 + idx * 16, *rec)
    pb[want_off:want_off + 512] = _enc_row95(want_row)
    for idx, f in enumerate(pre_facts):
        pb[pre_off + idx * 512:pre_off + (idx + 1) * 512] = _enc_row95(f)
    for idx, w in enumerate(w64):
        struct.pack_into("<I", pb, code_off + idx * 4, w)

    name_b = snm.encode("ascii")
    prog_off = 96
    states_off = ((prog_off + len(pb) + 15) // 16) * 16
    bundle = bytearray(states_off + len(sb))
    struct.pack_into(
        "<8I", bundle, 0,
        prog_off, len(pb), states_off, len(sb), ti, sti, si, len(name_b),
    )
    bundle[32:32 + len(name_b)] = name_b
    bundle[prog_off:prog_off + len(pb)] = pb
    bundle[states_off:states_off + len(sb)] = sb
    return elf_bytes, bytes(bundle), cb, {
        "prog_off": prog_off, "states_off": states_off, "smeta": smeta,
        "want_off": want_off, "pre_off": pre_off,
    }


def build_stage13_x86_bundle(
    elf_bytes, sym_name, pre_facts, want_row, places_spec, force_reg_farkas=False,
):
    ti, sti, si, snm, raw_code = _locate_elf_sym_bytes(elf_bytes, sym_name=sym_name)
    insns, _ = _decode_x86_stream_to_s8(raw_code)
    n_args = 8
    sb, cb, smeta = build_stage13_cfg_states(
        insns, n_args, pre_facts, want_row, places_spec, is_x86=True,
        force_reg_farkas=force_reg_farkas,
    )
    want_off = 32 + len(insns) * 16
    pre_off = want_off + 512
    pb = bytearray(pre_off + len(pre_facts) * 512)
    struct.pack_into(
        "<8I", pb, 0,
        len(insns), n_args, len(pre_facts), smeta["n_states"],
        want_off, pre_off, smeta["rows_off"], 0,
    )
    for idx, rec in enumerate(insns):
        struct.pack_into("<4I", pb, 32 + idx * 16, *rec)
    pb[want_off:want_off + 512] = _enc_row95(want_row)
    for idx, f in enumerate(pre_facts):
        pb[pre_off + idx * 512:pre_off + (idx + 1) * 512] = _enc_row95(f)

    name_b = snm.encode("ascii")
    prog_off = 96
    states_off = ((prog_off + len(pb) + 15) // 16) * 16
    bundle = bytearray(states_off + len(sb))
    struct.pack_into(
        "<8I", bundle, 0,
        prog_off, len(pb), states_off, len(sb), ti, sti, si, len(name_b),
    )
    bundle[32:32 + len(name_b)] = name_b
    bundle[prog_off:prog_off + len(pb)] = pb
    bundle[states_off:states_off + len(sb)] = sb
    return elf_bytes, bytes(bundle), cb, {
        "prog_off": prog_off, "states_off": states_off, "smeta": smeta,
        "want_off": want_off, "pre_off": pre_off, "insns": insns,
    }


def _run_native_cases(obj_path, sym_name, cases, workdir):
    """Execute Stage 13 natively on x86-64 Linux ELF or Apple Silicon MAP_JIT."""
    c_path = os.path.join(workdir, "s13_driver.c")
    exe_path = os.path.join(workdir, "s13_driver")

    manifest_lines = []
    for idx, (label, eb, bb, cb, exp) in enumerate(cases):
        ep = os.path.join(workdir, f"c{idx}_elf.bin")
        bp = os.path.join(workdir, f"c{idx}_bnd.bin")
        cp = os.path.join(workdir, f"c{idx}_crt.bin")
        with open(ep, "wb") as f:
            f.write(eb)
        with open(bp, "wb") as f:
            f.write(bb)
        with open(cp, "wb") as f:
            f.write(cb)
        manifest_lines.append((label, ep, bp, cp, exp))

    common_helpers = r"""
static uint64_t parse_u64_strict(const char *s, uint64_t max_v) {
    if (!s || *s == '\0' || *s == '-') { fprintf(stderr, "bad u64: %s\n", s ? s : "(null)"); exit(2); }
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (!end || *end != '\0' || v > max_v) { fprintf(stderr, "bad u64: %s\n", s); exit(2); }
    return (uint64_t)v;
}

static uint8_t *slurp_capped(const char *p, size_t max_bytes, size_t *out_n) {
    FILE *f = fopen(p, "rb");
    if (!f) { perror(p); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); fclose(f); exit(2); }
    long n = ftell(f);
    if (n < 0 || (uint64_t)n > (uint64_t)max_bytes) {
        fprintf(stderr, "bad size %ld for %s (cap %zu)\n", n, p, max_bytes);
        fclose(f);
        exit(2);
    }
    if (fseek(f, 0, SEEK_SET) != 0) { perror("fseek"); fclose(f); exit(2); }
    size_t sz = (size_t)n;
    uint8_t *b = (uint8_t *)malloc(sz > 0 ? sz : 1u);
    if (!b) { fclose(f); exit(2); }
    if (sz > 0 && fread(b, 1, sz, f) != sz) { fprintf(stderr, "short read %s\n", p); free(b); fclose(f); exit(2); }
    fclose(f);
    *out_n = sz;
    return b;
}
"""

    if IS_MAC_ARM:
        from test_mlkem_ring import _extract_relocated_arm64_text
        from pathlib import Path
        code_bytes, entry_off = _extract_relocated_arm64_text(Path(obj_path), sym_name)
        bin_p = os.path.join(workdir, "s13_arm64.text.bin")
        with open(bin_p, "wb") as f:
            f.write(code_bytes)
        driver_src = (
            r"""
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t (*vfn_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
"""
            + common_helpers
            + r"""
int main(int argc, char **argv) {
    if (argc < 8 || (argc - 3) % 5 != 0) { fprintf(stderr, "bad argc %d\n", argc); return 2; }
    size_t csz = 0;
    uint8_t *tmp = slurp_capped(argv[1], 16u * 1024u * 1024u, &csz);
    if (csz < 4u) { fprintf(stderr, "empty code image\n"); free(tmp); return 2; }
    uint64_t entry_off = parse_u64_strict(argv[2], (uint64_t)(csz - 4u));
    if ((entry_off & 3u) != 0) { fprintf(stderr, "misaligned entry %llu\n", (unsigned long long)entry_off); free(tmp); return 2; }
    if (!pthread_jit_write_protect_supported_np()) { free(tmp); return 2; }
    long pg_l = sysconf(_SC_PAGESIZE);
    size_t pg = (pg_l > 0) ? (size_t)pg_l : 16384u;
    size_t psz = (csz + pg - 1u) & ~(pg - 1u);
    void *mem = mmap(NULL, psz, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) { free(tmp); return 2; }
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, csz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, psz);
    free(tmp);
    vfn_t vfn = (vfn_t)((uint8_t *)mem + (size_t)entry_off);
    int n_cases = (argc - 3) / 5;
    int fails = 0;
    struct timespec t0, t1;
    if (clock_gettime(CLOCK_MONOTONIC, &t0) != 0) { munmap(mem, psz); return 2; }
    for (int i = 0; i < n_cases; i++) {
        const char *lbl = argv[3 + i * 5];
        size_t en = 0, bn = 0, cn = 0;
        uint8_t *eb = slurp_capped(argv[3 + i * 5 + 1], 1048576u, &en);
        uint8_t *bb = slurp_capped(argv[3 + i * 5 + 2], 16777216u, &bn);
        uint8_t *cb = slurp_capped(argv[3 + i * 5 + 3], 16777216u, &cn);
        uint64_t exp = parse_u64_strict(argv[3 + i * 5 + 4], 1u);
        uint64_t got = vfn(eb, (uint64_t)en, bb, (uint64_t)bn, cb, (uint64_t)cn);
        if (got != exp) {
            fprintf(stderr, "FAIL %s: got=%llu want=%llu\n", lbl, (unsigned long long)got, (unsigned long long)exp);
            fails++;
        }
        free(eb); free(bb); free(cb);
    }
    if (clock_gettime(CLOCK_MONOTONIC, &t1) != 0) { munmap(mem, psz); return 2; }
    munmap(mem, psz);
    double ms = (t1.tv_sec - t0.tv_sec) * 1000.0 + (t1.tv_nsec - t0.tv_nsec) / 1e6;
    printf("STAGE13_NATIVE %d/%d fails=%d %.3fms\n", n_cases - fails, n_cases, fails, ms);
    return fails ? 1 : 0;
}
"""
        )
        with open(c_path, "w", encoding="utf-8") as f:
            f.write(driver_src)
        subprocess.run(["cc", "-O2", "-Wall", "-Wextra", c_path, "-o", exe_path], check=True)
        cmd = [exe_path, bin_p, str(entry_off)]
    else:
        driver_src = (
            f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern uint64_t {sym_name}(
    const uint8_t *elf, uint64_t en,
    const uint8_t *bundle, uint64_t bn,
    const uint8_t *certs, uint64_t cn);
"""
            + common_helpers
            + f"""
int main(int argc, char **argv) {{
    if (argc < 6 || (argc - 1) % 5 != 0) {{ fprintf(stderr, "bad argc %d\\n", argc); return 2; }}
    int n_cases = (argc - 1) / 5;
    int fails = 0;
    struct timespec t0, t1;
    if (clock_gettime(CLOCK_MONOTONIC, &t0) != 0) return 2;
    for (int i = 0; i < n_cases; i++) {{
        const char *lbl = argv[1 + i * 5];
        size_t en = 0, bn = 0, cn = 0;
        uint8_t *eb = slurp_capped(argv[1 + i * 5 + 1], 1048576u, &en);
        uint8_t *bb = slurp_capped(argv[1 + i * 5 + 2], 16777216u, &bn);
        uint8_t *cb = slurp_capped(argv[1 + i * 5 + 3], 16777216u, &cn);
        uint64_t exp = parse_u64_strict(argv[1 + i * 5 + 4], 1u);
        uint64_t got = {sym_name}(eb, (uint64_t)en, bb, (uint64_t)bn, cb, (uint64_t)cn);
        if (got != exp) {{
            fprintf(stderr, "FAIL %s: got=%llu want=%llu\\n", lbl, (unsigned long long)got, (unsigned long long)exp);
            fails++;
        }}
        free(eb); free(bb); free(cb);
    }}
    if (clock_gettime(CLOCK_MONOTONIC, &t1) != 0) return 2;
    double ms = (t1.tv_sec - t0.tv_sec) * 1000.0 + (t1.tv_nsec - t0.tv_nsec) / 1e6;
    printf("STAGE13_NATIVE %d/%d fails=%d %.3fms\\n", n_cases - fails, n_cases, fails, ms);
    return fails ? 1 : 0;
}}
"""
        )
        with open(c_path, "w", encoding="utf-8") as f:
            f.write(driver_src)
        subprocess.run(["cc", "-O2", "-Wall", "-Wextra", c_path, obj_path, "-o", exe_path], check=True)
        cmd = [exe_path]

    for lbl, ep, bp, cp, exp in manifest_lines:
        cmd.extend([lbl, ep, bp, cp, str(exp)])
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"native Stage 13 driver failed:\n{r.stdout}\n{r.stderr}")
    return r.stdout.strip()


class TestVerifierStage13(unittest.TestCase):
    def test_stage13_dual_isa_loops_joins_self_verify_and_attacks(self):
        src = os.path.join(VER, "verifier_stage13.ode")
        with tempfile.TemporaryDirectory(prefix="ode_stage13_") as d:
            jobs = [
                (src, arch, os.path.join(d, f"s13_{arch}.o"), os.path.join(d, f"s13_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            objs, syms, covs = {}, {}, {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                for arch, obj, res in pool.map(_pack_stage13_arch, jobs):
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertEqual(res["contract_b32"], EXPECTED_STAGE13_CONTRACT)
                    self.assertEqual(res["coverage"]["hooks"], 0)
                    self.assertEqual(res["coverage"]["undef_symbols"], 0)
                    self.assertEqual(res["coverage"]["extra_exec_sections"], 0)
                    objs[arch] = obj
                    syms[arch] = res["symbol"]
                    covs[arch] = res["coverage"]

            self.assertEqual(syms["x86_64"], syms["arm64"])
            print(
                f"stage13_pack: x86_64={covs['x86_64']['functions']} fns / {covs['x86_64']['instructions']} insns "
                f"({covs['x86_64']['code_bytes']} B), "
                f"arm64={covs['arm64']['functions']} fns / {covs['arm64']['instructions']} insns "
                f"({covs['arm64']['code_bytes']} B), contract={EXPECTED_STAGE13_CONTRACT}",
                file=sys.stderr,
            )

            cases = []  # (label, elf_bytes, bundle_bytes, certs_bytes, expected_ret)

            # ---- 1. Real compiled looping & diamond-join Ode programs on BOTH ISAs ----
            add_loop_src = """\
fn add_loop(a: number, n: number) -> u64
    requires a <= 1000, n <= 1000
    returns a + n
    trace depends on a, n
    stack 0
{
    var acc: u64 := a
    var i: u64 := 0
    while i < n
        maintains i <= n, acc == a + i
        decreases n - i
    {
        acc := acc + 1
        i := i + 1
    }
    return acc
}
"""
            # AArch64 add_loop: x0=a(v1), x1=n(v2), scratch regs r2..r7 start as v3..v8;
            # loop header pc=4 keeps preserved r2=v3, r3=v4, r6=v7, r7=v8 and loop vars r4=acc(v9), r5=i(v10).
            eb_a_add, sym_a_add = _compile_arm64_elf(add_loop_src, "add_loop", d)
            a_add_places = {
                4: {
                    "n_vars": 10,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(9), _r_var(10), _r_var(7), _r_var(8)],
                    "facts": (
                        _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(2))]
                        + [_r_ge(_r_var(9), _r_add(_r_var(1), _r_var(10))), _r_le(_r_var(9), _r_add(_r_var(1), _r_var(10)))]
                    ),
                    "measure": _r_sub(_r_var(2), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {
                        **{k: _r_var(k) for k in range(1, 9)},
                        9: cr[4], 10: cr[5],
                    },
                }
            }
            arm_add_loop = build_stage13_arm64_bundle(
                eb_a_add, sym_a_add, 2,
                _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000),
                _r_add(_r_var(1), _r_var(2)), a_add_places,
            )
            cases.append(("loop_arm64_add_loop", arm_add_loop[0], arm_add_loop[1], arm_add_loop[2], 1))

            # x86-64 add_loop: v2=rdi(a), v3=rsi(n); r6=acc(v9), r5=i(v10); pc=2
            eb_x_add, sym_x_add = _compile_x86_elf(add_loop_src, "add_loop", d)
            x_add_places = {
                2: {
                    "n_vars": 10,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(5), _r_var(10), _r_var(9), _r_var(8)],
                    "facts": (
                        _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(3))]
                        + [_r_ge(_r_var(9), _r_add(_r_var(2), _r_var(10))), _r_le(_r_var(9), _r_add(_r_var(2), _r_var(10)))]
                    ),
                    "measure": _r_sub(_r_var(3), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {
                        **{k: _r_var(k) for k in range(1, 9)},
                        9: cr[6], 10: cr[5],
                    },
                }
            }
            x86_add_loop = build_stage13_x86_bundle(
                eb_x_add, sym_x_add,
                _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000),
                _r_add(_r_var(2), _r_var(3)), x_add_places,
            )
            cases.append(("loop_x86_add_loop", x86_add_loop[0], x86_add_loop[1], x86_add_loop[2], 1))

            # ---- 2. double_loop (non-unit acc == 2 * i -> exact Stage-6 w_b = 2) ----
            dbl_loop_src = """\
fn double_loop(n: number) -> u64
    requires n <= 1000
    returns n + n
    trace depends on n
    stack 0
{
    var acc: u64 := 0
    var i: u64 := 0
    while i < n
        maintains i <= n, acc == 2 * i
        decreases n - i
    {
        acc := acc + 2
        i := i + 1
    }
    return acc
}
"""
            eb_a_dbl, sym_a_dbl = _compile_arm64_elf(dbl_loop_src, "double_loop", d)
            a_dbl_places = {
                4: {
                    "n_vars": 10,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(9), _r_var(10), _r_var(7), _r_var(8)],
                    "facts": (
                        _r_rng(1, 0, 1000)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(1))]
                        + [_r_ge(_r_var(9), _r_scale(_r_var(10), 2)), _r_le(_r_var(9), _r_scale(_r_var(10), 2))]
                    ),
                    "measure": _r_sub(_r_var(1), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[4], 10: cr[5]},
                }
            }
            arm_dbl_loop = build_stage13_arm64_bundle(
                eb_a_dbl, sym_a_dbl, 1, _r_rng(1, 0, 1000), _r_scale(_r_var(1), 2), a_dbl_places,
            )
            cases.append(("loop_arm64_double_loop", arm_dbl_loop[0], arm_dbl_loop[1], arm_dbl_loop[2], 1))

            eb_x_dbl, sym_x_dbl = _compile_x86_elf(dbl_loop_src, "double_loop", d)
            x_dbl_places = {
                2: {
                    "n_vars": 10,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(5), _r_var(10), _r_var(9), _r_var(8)],
                    "facts": (
                        _r_rng(2, 0, 1000)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(2))]
                        + [_r_ge(_r_var(9), _r_scale(_r_var(10), 2)), _r_le(_r_var(9), _r_scale(_r_var(10), 2))]
                    ),
                    "measure": _r_sub(_r_var(2), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[6], 10: cr[5]},
                }
            }
            x86_dbl_loop = build_stage13_x86_bundle(
                eb_x_dbl, sym_x_dbl, _r_rng(2, 0, 1000), _r_scale(_r_var(2), 2), x_dbl_places,
            )
            cases.append(("loop_x86_double_loop", x86_dbl_loop[0], x86_dbl_loop[1], x86_dbl_loop[2], 1))

            # ---- 3. two_seq_loops (lexicographic frame_id progression 0 -> h1 -> h2 -> RET) ----
            seq_src = """\
fn two_seq_loops(a: number, n: number) -> u64
    requires a <= 1000, n <= 1000
    returns a + 3 * n
    trace depends on a, n
    stack 0
{
    var acc: u64 := a
    var i: u64 := 0
    while i < n
        maintains i <= n, acc == a + i
        decreases n - i
    {
        acc := acc + 1
        i := i + 1
    }
    var j: u64 := 0
    while j < n
        maintains j <= n, acc == a + n + 2 * j
        decreases n - j
    {
        acc := acc + 2
        j := j + 1
    }
    return acc
}
"""
            eb_a_seq, sym_a_seq = _compile_arm64_elf(seq_src, "two_seq_loops", d)
            a_seq_places = {
                4: {
                    "order": 0, "n_vars": 10,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(9), _r_var(10), _r_var(7), _r_var(8)],
                    "facts": (
                        _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(2))]
                        + [_r_ge(_r_var(9), _r_add(_r_var(1), _r_var(10))), _r_le(_r_var(9), _r_add(_r_var(1), _r_var(10)))]
                    ),
                    "measure": _r_sub(_r_var(2), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[4], 10: cr[5]},
                },
                16: {
                    "order": 1, "n_vars": 10,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(9), _r_var(10), _r_var(7), _r_var(8)],
                    "facts": (
                        _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(2))]
                        + [
                            _r_ge(_r_var(9), _r_add(_r_add(_r_var(1), _r_var(2)), _r_scale(_r_var(10), 2))),
                            _r_le(_r_var(9), _r_add(_r_add(_r_var(1), _r_var(2)), _r_scale(_r_var(10), 2))),
                        ]
                    ),
                    "measure": _r_sub(_r_var(2), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[4], 10: cr[5]},
                },
            }
            arm_seq = build_stage13_arm64_bundle(
                eb_a_seq, sym_a_seq, 2,
                _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000),
                _r_add(_r_var(1), _r_scale(_r_var(2), 3)), a_seq_places,
            )
            cases.append(("loop_arm64_two_seq_loops", arm_seq[0], arm_seq[1], arm_seq[2], 1))

            eb_x_seq, sym_x_seq = _compile_x86_elf(seq_src, "two_seq_loops", d)
            x_seq_places = {
                2: {
                    "order": 0, "n_vars": 10,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(5), _r_var(10), _r_var(9), _r_var(8)],
                    "facts": (
                        _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(3))]
                        + [_r_ge(_r_var(9), _r_add(_r_var(2), _r_var(10))), _r_le(_r_var(9), _r_add(_r_var(2), _r_var(10)))]
                    ),
                    "measure": _r_sub(_r_var(3), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[6], 10: cr[5]},
                },
                8: {
                    "order": 1, "n_vars": 10,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(5), _r_var(10), _r_var(9), _r_var(8)],
                    "facts": (
                        _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(3))]
                        + [
                            _r_ge(_r_var(9), _r_add(_r_add(_r_var(2), _r_var(3)), _r_scale(_r_var(10), 2))),
                            _r_le(_r_var(9), _r_add(_r_add(_r_var(2), _r_var(3)), _r_scale(_r_var(10), 2))),
                        ]
                    ),
                    "measure": _r_sub(_r_var(3), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[6], 10: cr[5]},
                },
            }
            x86_seq = build_stage13_x86_bundle(
                eb_x_seq, sym_x_seq,
                _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000),
                _r_add(_r_var(2), _r_scale(_r_var(3), 3)), x_seq_places,
            )
            cases.append(("loop_x86_two_seq_loops", x86_seq[0], x86_seq[1], x86_seq[2], 1))

            # ---- 4. Forward diamond join (`kind == 1`, `hi > si`) + forced `cert_off != 0` Farkas reg proof ----
            join_both_src = """\
fn diamond_merge(x: number, y: number) -> u64
    requires x <= 1000, y <= 1000
    returns x + y + 6
    trace depends on x, y
    stack 0
{
    var r: u64 := 0
    if x < y {
        r := x + y + 1
    } else {
        r := y + x + 1
    }
    join maintains r == x + y + 1
    return r + 5
}
"""
            eb_x_dm, sym_x_dm = _compile_x86_elf(join_both_src, "diamond_merge", d)
            insns_dm, _ = _decode_x86_stream_to_s8(_locate_elf_sym_bytes(eb_x_dm, sym_name=sym_x_dm)[4])
            x_join_pc = next(imm for (op, _d, _s, imm) in insns_dm if op == 11)
            x_dm_places = {
                x_join_pc: {
                    "order": 0, "n_vars": 9,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(5), _r_var(6), _r_var(9), _r_var(8)],
                    "facts": (
                        _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000)
                        + [
                            _r_ge(_r_var(9), _r_add(_r_add(_r_var(2), _r_var(3)), _r_const(1))),
                            _r_le(_r_var(9), _r_add(_r_add(_r_var(2), _r_var(3)), _r_const(1))),
                        ]
                    ),
                    "measure": None,
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[6]},
                }
            }
            x86_dm = build_stage13_x86_bundle(
                eb_x_dm, sym_x_dm, _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000),
                _r_add(_r_add(_r_var(2), _r_var(3)), _r_const(6)), x_dm_places,
            )
            cases.append(("join_x86_diamond_merge", x86_dm[0], x86_dm[1], x86_dm[2], 1))

            # Natural asymmetric `cert_off != 0` positive: with `x == y` (`v2 >= v3`, `v3 >= v2`),
            # `hi_regs[2]` (`rsi`) carries `v2` while `si_regs[2]` holds `v3`, forcing non-trivial
            # asymmetric Farkas certificates `c0` (proving `v2 >= v3`) and `c1` (proving `v2 <= v3`).
            eq_join_src = """\
fn eq_arg_join(x: number, y: number) -> u64
    requires x <= 1000, y <= 1000, x == y
    returns x + 1
    trace depends on x, y
    stack 0
{
    var r: u64 := y
    return r + 1
}
"""
            eb_x_eqj, sym_x_eqj = _compile_x86_elf(eq_join_src, "eq_arg_join", d)
            eqj_pre = (
                _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000)
                + [_r_ge(_r_var(2), _r_var(3)), _r_le(_r_var(2), _r_var(3))]
            )
            eqj_places = {
                1: {
                    "order": 0, "n_vars": 8,
                    "regs": [_r_var(1), _r_var(2), _r_var(2), _r_var(4), _r_var(5), _r_var(6), _r_var(2), _r_var(8)],
                    "facts": list(eqj_pre),
                    "measure": None,
                    "subst_fn": lambda cr, _cf, _ib: {k: _r_var(k) for k in range(1, 9)},
                }
            }
            x86_dm_farkas = build_stage13_x86_bundle(
                eb_x_eqj, sym_x_eqj, eqj_pre, _r_add(_r_var(2), _r_const(1)), eqj_places,
            )
            fk_arr = x86_dm_farkas[3]["smeta"]["arrivals"][0]
            fk_cert_off, fk_c0, fk_c1 = fk_arr["reg_certs"][2]
            self.assertNotEqual(fk_cert_off, 0)
            self.assertNotEqual(fk_c0, fk_c1)
            cases.append(("join_x86_asymmetric_reg_farkas", x86_dm_farkas[0], x86_dm_farkas[1], x86_dm_farkas[2], 1))

            eb_a_dm, sym_a_dm = _compile_arm64_elf(join_both_src, "diamond_merge", d)
            _, _, _, _, words_a_dm = _locate_elf_sym(eb_a_dm, sym_name=sym_a_dm)
            arm_recs_dm = [r for i, w in enumerate(words_a_dm) for r in _decode_arm64_word_py(w, i)]
            a_join_pc = next(imm for (op, _d, _s, imm) in arm_recs_dm if op == 11)
            a_dm_places = {
                a_join_pc: {
                    "order": 0, "n_vars": 9,
                    "regs": [_r_var(1), _r_var(2), _r_var(3), _r_var(4), _r_var(9), _r_var(6), _r_var(7), _r_var(8)],
                    "facts": (
                        _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000)
                        + [
                            _r_ge(_r_var(9), _r_add(_r_add(_r_var(1), _r_var(2)), _r_const(1))),
                            _r_le(_r_var(9), _r_add(_r_add(_r_var(1), _r_var(2)), _r_const(1))),
                        ]
                    ),
                    "measure": None,
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[4]},
                }
            }
            arm_dm = build_stage13_arm64_bundle(
                eb_a_dm, sym_a_dm, 2, _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000),
                _r_add(_r_add(_r_var(1), _r_var(2)), _r_const(6)), a_dm_places,
            )
            cases.append(("join_arm64_diamond_merge", arm_dm[0], arm_dm[1], arm_dm[2], 1))

            # ---- 5. Partitioned dual-ISA self-verification from s13_arm64.o & s13_x86_64.o ----
            with open(objs["arm64"], "rb") as f:
                s13_arm64_elf = f.read()
            with open(objs["x86_64"], "rb") as f:
                s13_x86_elf = f.read()

            # Self-verify `reg_of` (all 4 partitions covering 0..31) straight from s13_arm64.o
            _, reg_comp = ode_tool.compile_source(
                os.path.join(TASKS, "verifier_arm64_decode_reference.ode"), ["reg_of"], target="arm64",
                stores=(VER, TASKS),
            )
            reg_raw = _locate_elf_sym(reg_comp[0]["elf"], sym_name="reg_of")[4]
            reg_code = b"".join(struct.pack("<I", w) for w in reg_raw)
            loc_r = _locate_elf_sym(s13_arm64_elf, match_code=reg_code)
            for tag, pre_f, want_v in [
                ("0_3", _r_rng(1, 0, 3), _r_var(1)),
                ("4_7", _r_rng(1, 4, 7), _r_const(8)),
                ("8_11", _r_rng(1, 8, 11), _r_sub(_r_var(1), _r_const(4))),
                ("12_31", _r_rng(1, 12, 31), _r_const(8)),
            ]:
                b_sv = build_stage13_arm64_bundle(s13_arm64_elf, None, 1, pre_f, want_v, {}, loc=loc_r)
                cases.append((f"self_s13_arm64_reg_of_{tag}", b_sv[0], b_sv[1], b_sv[2], 1))

            # Self-verify `is_rex_ri_fn` (all 4 partitions covering 0..255) straight from s13_x86_64.o
            _, xri_comp = ode_tool.compile_source(
                os.path.join(TASKS, "verifier_x86_decode_reference.ode"), ["is_rex_ri_fn"], target="x86_64",
                stores=(VER, TASKS),
            )
            xri_code = _locate_elf_sym_bytes(xri_comp[0]["elf"], sym_name="is_rex_ri_fn")[4]
            ti_x, sti_x, si_x, snm_x, raw_x = _locate_elf_sym_bytes(s13_x86_elf, match_code=xri_code)
            for tag, pre_f, want_v in [
                ("0_71", _r_rng(1, 0, 71), _r_const(0)),
                ("72", _r_eq(1, 72), _r_const(1)),
                ("73", _r_eq(1, 73), _r_const(1)),
                ("74_255", _r_rng(1, 74, 255), _r_const(0)),
            ]:
                b_sv = build_stage11_bundle(s13_x86_elf, ti_x, sti_x, si_x, snm_x, raw_x, pre_f, want_v)
                cases.append((f"self_s13_x86_is_rex_ri_{tag}", b_sv[0], b_sv[1], b_sv[2], 1))

            # ---- 6. 28 Adversarial Soundness, Loop, CFG, Termination, & ELF Attacks (all must return 0!) ----
            eb_b, bb_b, cb_b, meta_b = x86_dbl_loop
            s_off = meta_b["states_off"]
            sm = meta_b["smeta"]
            back_arr = next(a for a in sm["arrivals"] if a["is_back"])
            fwd_arr = next(a for a in sm["arrivals"] if not a["is_back"])
            hi_loop = back_arr["hi"]
            si_back = back_arr["si"]

            # Attack 1: Corrupt termination decrease cert (`dec_c` -> `ge0_c`)
            c1 = bytearray(cb_b)
            struct.pack_into("<I", c1, back_arr["place_off"] + 16, back_arr["ge0_c"])
            cases.append(("atk01_bad_term_decrease", eb_b, bb_b, bytes(c1), 0))

            # Attack 2: Corrupt termination non-negativity cert (`ge0_c` -> `dec_c`)
            c2 = bytearray(cb_b)
            struct.pack_into("<I", c2, back_arr["place_off"] + 12, back_arr["dec_c"])
            cases.append(("atk02_bad_term_ge0", eb_b, bb_b, bytes(c2), 0))

            # Attack 3 (isolated cross-frame cycle at EQUAL PC): Duplicate loop header `hi_loop`
            # (pc=2) into a new state `h_alt` (`h_alt > hi_loop`, `pc=2`, `frame_id=h_alt`, valid
            # `kind==0` header copy) and append an identical valid arrival from `h_alt` whose
            # `succ0` points back to `hi_loop` (`hi_loop < si`, equal PC, `states[si].frame_id == h_alt != hi_loop`)!
            # Wait: even simpler — take `x86_dbl_loop`, copy `hi_loop` -> `si_back`'s PC IS ALREADY `2 == hi_loop.pc`!
            # Copy state `hi_loop` to a higher-index twin `h2` (`kind=0, pc=2, frame_id=h2`, same outgoing body with
            # `frame_id=h2`), so every normal edge and PC match 100%, and redirect ONLY the back-edge of `h2` to `hi_loop`!
            def _make_same_pc_cross_frame(eb_in, bb_in, cb_in, meta_in):
                pb_off = meta_in["prog_off"]
                st_off = meta_in["states_off"]
                sm_in = meta_in["smeta"]
                old_n = sm_in["n_states"]
                old_rows_off = sm_in["rows_off"]
                b_arr = next(a for a in sm_in["arrivals"] if a["is_back"])
                h1 = b_arr["hi"]
                # Clone the entire loop subgraph `h1 .. old_n - 1` (size `k = old_n - h1`) at indices `old_n .. old_n + k - 1`
                # with `frame_id = h2 = old_n` and shifted `succ0/succ1`!
                k = old_n - h1
                new_n = old_n + k
                new_rows_off = new_n * 64
                old_hdrs = [list(struct.unpack_from("<16I", bb_in, st_off + i * 64)) for i in range(old_n)]
                row_bytes = bb_in[st_off + old_rows_off:]
                new_hdrs = [list(h) for h in old_hdrs]
                for idx in range(h1, old_n):
                    h = list(old_hdrs[idx])
                    # Shift normal successors inside `[h1 .. old_n - 1]` by `+k`, and set `frame_id = old_n`!
                    if h[10] == 0:
                        if h[6] != DEAD and h[6] >= h1:
                            h[6] += k
                        if h[7] != DEAD and h[7] >= h1:
                            h[7] += k
                    else:
                        # Back-edge of twin `h2` targets `h2 = old_n` (valid) OR `h1` (cross-frame attack!)
                        h[6] = old_n
                    h[13] = old_n  # frame_id = h2
                    new_hdrs.append(h)

                def _pack_hdrs(hdrs_list):
                    new_sb = bytearray(new_rows_off)
                    for i, hv in enumerate(hdrs_list):
                        struct.pack_into("<16I", new_sb, i * 64, *hv)
                    new_sb.extend(row_bytes)
                    new_bb = bytearray(bb_in[:st_off]) + new_sb
                    struct.pack_into("<I", new_bb, 12, len(new_sb))          # states_len
                    struct.pack_into("<I", new_bb, pb_off + 12, len(hdrs_list))  # n_states
                    struct.pack_into("<I", new_bb, pb_off + 24, new_rows_off)    # rows_off
                    return bytes(new_bb)

                bb_valid_twin = _pack_hdrs(new_hdrs)
                # Now change ONLY twin back-edge's `succ0` from `h2` (`old_n`) to `h1` (SAME PC, SAME regs/facts/place_off, ONLY `frame_id != hi`!)
                bad_hdrs = [list(h) for h in new_hdrs]
                twin_back_si = b_arr["si"] + k
                bad_hdrs[twin_back_si][6] = h1
                bb_cross_frame = _pack_hdrs(bad_hdrs)
                return bb_valid_twin, bb_cross_frame

            bb_twin_ok, bb_twin_cross = _make_same_pc_cross_frame(eb_b, bb_b, cb_b, meta_b)
            cases.append(("pos_twin_loop_frame_valid", eb_b, bb_twin_ok, cb_b, 1))
            cases.append(("atk03_isolated_cross_frame_backedge", eb_b, bb_twin_cross, cb_b, 0))

            # Attack 4: Entry-argument forgery — corrupt `subst[2]` away from `unit_var(2)`
            c4 = bytearray(cb_b)
            struct.pack_into("<Q", c4, fwd_arr["subst_off"] + 1 * 512, 1)
            cases.append(("atk04_entry_arg_forgery", eb_b, bb_b, bytes(c4), 0))

            # Attack 5: Wrong invariant Farkas cert (`acc >= 2*i` item 4 pointed at `n >= 0` item 0 cert)
            c5 = bytearray(cb_b)
            inv0_c = back_arr["inv_step_offs"][0][1]
            struct.pack_into("<I", c5, back_arr["items_off"] + (8 + 4) * 16 + 4, inv0_c)
            cases.append(("atk05_broken_loop_invariant_cert", eb_b, bb_b, bytes(c5), 0))

            # Attack 6: Stale `flag_valid == 1` on `place` target `hi`
            b6 = bytearray(bb_b)
            struct.pack_into("<I", b6, s_off + hi_loop * 64 + 20, 1)
            cases.append(("atk06_stale_flag_at_place", eb_b, bytes(b6), cb_b, 0))

            # Attack 7: PC mismatch on `PLACE_ARRIVE` edge
            b7 = bytearray(bb_b)
            old_pc = struct.unpack_from("<I", b7, s_off + si_back * 64)[0]
            struct.pack_into("<I", b7, s_off + si_back * 64, old_pc + 1)
            cases.append(("atk07_place_pc_mismatch", eb_b, bytes(b7), cb_b, 0))

            # Attack 8: Place target `kind == 1` refusal (`states[hi_loop].kind = 1`)
            b8 = bytearray(bb_b)
            struct.pack_into("<I", b8, s_off + hi_loop * 64 + 40, 1)
            cases.append(("atk08_place_target_kind_1", eb_b, bytes(b8), cb_b, 0))

            # Attack 9: Forged `frame_id` jump across normal `kind == 0` step
            b9 = bytearray(bb_b)
            s0_next = struct.unpack_from("<I", b9, s_off + 24)[0]
            struct.pack_into("<I", b9, s_off + s0_next * 64 + 52, hi_loop)
            cases.append(("atk09_forged_frame_jump_normal", eb_b, bytes(b9), cb_b, 0))

            # Attack 10: Non-zero `place_off` on a `kind == 0` state
            b10 = bytearray(bb_b)
            struct.pack_into("<I", b10, s_off + 44, 16)
            cases.append(("atk10_nonzero_place_off_normal", eb_b, bytes(b10), cb_b, 0))

            # Attack 11: Unknown state `kind == 2`
            b11 = bytearray(bb_b)
            struct.pack_into("<I", b11, s_off + si_back * 64 + 40, 2)
            cases.append(("atk11_unknown_state_kind", eb_b, bytes(b11), cb_b, 0))

            # Attack 12: Non-zero reserved `rsv0` (+56) in `StateHdr`
            b12 = bytearray(bb_b)
            struct.pack_into("<I", b12, s_off + si_back * 64 + 56, 1)
            cases.append(("atk12_nonzero_rsv0", eb_b, bytes(b12), cb_b, 0))

            # Attack 13: Wrong `is_back` flag in `PlaceCert` (`0` on back-edge)
            c13 = bytearray(cb_b)
            struct.pack_into("<I", c13, back_arr["place_off"] + 8, 0)
            cases.append(("atk13_wrong_is_back_flag", eb_b, bb_b, bytes(c13), 0))

            # Attack 14 (precise w_b == 2 target): Locate lane-10 (`2*i`) step block in `acc >= 2*i`
            # invariant, assert `old_wb == 2`, and mutate `2 -> 3`!
            c14 = bytearray(cb_b)
            step10_base = back_arr["inv_step_offs"][4][3][10]
            old_wb = struct.unpack_from("<Q", c14, step10_base + 1552)[0]
            self.assertEqual(old_wb, 2, f"expected Stage-6 weight 2 on lane 10, got {old_wb}")
            struct.pack_into("<Q", c14, step10_base + 1552, 3)
            cases.append(("atk14_corrupt_subst_weight_2", eb_b, bb_b, bytes(c14), 0))

            # Attack 15: Non-zero trailing unused lane `k > n_vars` in loop-header register row
            b15 = bytearray(bb_b)
            hi_reg_row = struct.unpack_from("<I", b15, s_off + hi_loop * 64 + 8)[0]
            struct.pack_into("<Q", b15, s_off + sm["rows_off"] + hi_reg_row * 512 + 15 * 16, 1)
            cases.append(("atk15_nonzero_unused_var_lane", eb_b, bytes(b15), cb_b, 0))

            # Attack 16: Tamper raw x86-64 `.text` loop-body instruction (`add r9, 2` -> `add r9, 3`),
            # verifying exact decoded op + symbol-relative offset first!
            self.assertEqual(meta_b["insns"][4], (4, 6, 0, 2))
            e16 = bytearray(eb_b)
            parsed_e = ode_audit.parse_elf64(eb_b)
            tsec = parsed_e["by_name"][".text"][0]
            sym_d = next(s for s in parsed_e["symbols"] if s["name"] == sym_x_dbl)
            imm_file_off = tsec["offset"] + sym_d["value"] + 22
            self.assertEqual(e16[imm_file_off - 3:imm_file_off + 1], bytes([0x49, 0x83, 0xC1, 0x02]))
            e16[imm_file_off] = 3
            cases.append(("atk16_tamper_x86_loop_body_text", bytes(e16), bb_b, cb_b, 0))

            # ---- Audit-26 Critical #1, #2, #3 & Precision Discriminating Negatives ----
            eb_aa, bb_aa, cb_aa, meta_aa = arm_add_loop
            aa_s_off = meta_aa["states_off"]
            aa_nodes = meta_aa["smeta"]["nodes"]

            # Attack 17 (Audit-26 Critical #1a): AArch64 MOV edge fabricates `flag_valid = 0 -> 1`!
            # State 0 (`pc=0`, NOP `MOV x0, x0`) has `flag_valid == 0`; set `succ0.flag_valid = 1`.
            b17 = bytearray(bb_aa)
            s0_aa_next = aa_nodes[0]["succ0"]
            self.assertEqual(aa_nodes[0]["flag_valid"], 0)
            self.assertEqual(aa_nodes[s0_aa_next]["flag_valid"], 0)
            struct.pack_into("<I", b17, aa_s_off + s0_aa_next * 64 + 20, 1)
            cases.append(("atk17_arm64_flag_forge_valid", eb_aa, bytes(b17), cb_aa, 0))

            # Attack 18 (Audit-26 Critical #1b, ISOLATED): Clone byte-identical `(fa, fb)` flag rows
            # to a new row index `alt_frow` at the end of `states` and point `nd_jcc.flag_row = alt_frow`.
            # Stage 8 `v_check_jcc_side95` sees identical bytes and STILL passes; ONLY `v_arm64_flag_edge_ok`
            # (`succ.flag_row != si.flag_row`) rejects it!
            nd_mov_after_cmp = next(n for n in aa_nodes if n["kind"] == 0 and n["pc"] == 6)
            self.assertEqual(nd_mov_after_cmp["flag_valid"], 1)
            nd_jcc = aa_nodes[nd_mov_after_cmp["succ0"]]
            self.assertEqual(nd_jcc["flag_valid"], 1)
            aa_rows_off = meta_aa["smeta"]["rows_off"]
            old_sl = struct.unpack_from("<I", bb_aa, 12)[0]
            self.assertEqual((old_sl - aa_rows_off) % 512, 0)
            alt_frow = (old_sl - aa_rows_off) // 512
            orig_frow_off = aa_s_off + aa_rows_off + nd_jcc["flag_row"] * 512
            cloned_pair = bb_aa[orig_frow_off:orig_frow_off + 1024]
            b18 = bytearray(bb_aa) + cloned_pair
            struct.pack_into("<I", b18, 12, old_sl + 1024)
            struct.pack_into("<I", b18, aa_s_off + nd_jcc["si"] * 64 + 12, alt_frow)
            cases.append(("atk18_arm64_isolated_flag_row_index_swap", eb_aa, bytes(b18), cb_aa, 0))

            # Attack 19 (Audit-26 Critical #2a): Out-of-scope `want_row` mentioning `v_9` with forward
            # place introducing `v_9 == 0` (`n_args = 2`, function returns constant 0)!
            ret0_src = """\
fn ret_zero_2(a: number, b: number) -> u64
    requires a <= 10, b <= 10
    returns 0
    trace depends on a, b
    stack 0
{
    var z: u64 := 0
    return z
}
"""
            eb_rz, sym_rz = _compile_arm64_elf(ret0_src, "ret_zero_2", d)
            # Place at pc=4 (after `mov x8, #0; mov x0, x8`, right before `RET`) introduces
            # `v_9 == 0` with `subst[9] = 0`, while `want_row = v_9` (out-of-scope lane > n_args)!
            rz_places = {
                4: {
                    "order": 0, "n_vars": 9,
                    "regs": [_r_var(9), _r_var(2), _r_var(3), _r_var(4), _r_var(9), _r_var(6), _r_var(7), _r_var(8)],
                    "facts": [_r_ge(_r_var(9), _r_const(0)), _r_le(_r_var(9), _r_const(0))],
                    "measure": None,
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: _r_const(0)},
                }
            }
            rz_ok = build_stage13_arm64_bundle(eb_rz, sym_rz, 2, [], _r_const(0), rz_places)
            cases.append(("pos_arm64_in_scope_ret0", rz_ok[0], rz_ok[1], rz_ok[2], 1))
            rz_bad_want = build_stage13_arm64_bundle(eb_rz, sym_rz, 2, [], _r_var(9), rz_places)
            cases.append(("atk19_out_of_scope_want_row", rz_bad_want[0], rz_bad_want[1], rz_bad_want[2], 0))

            # Attack 20 (Audit-26 Critical #2b): Valid 1st pre-fact + out-of-scope trailing 2nd pre-fact
            # (`v_9 >= 0` with `n_args = 2`), verifying ALL precondition rows are checked!
            rz_bad_pre = build_stage13_arm64_bundle(
                eb_rz, sym_rz, 2, [_r_rng(1, 0, 10)[0], _r_ge(_r_var(9), _r_const(0))], _r_const(0), {},
            )
            cases.append(("atk20_out_of_scope_trailing_pre_fact", rz_bad_pre[0], rz_bad_pre[1], rz_bad_pre[2], 0))

            # Attack 21 (Audit-26 Critical #3): AArch64 `n_args = 1` reading `x1` before write (`mov x0, x1; ret`)
            # with ONLY `states[0].regs[1]` forged to `const(0)` while `r0, r2..r7` stay `v1, v3..v8`!
            read_x1_src = """\
fn read_x1(a: number, b: number) -> u64
    requires a <= 10, b <= 10
    returns b
    trace depends on a, b
    stack 0
{
    return b
}
"""
            eb_rx1, sym_rx1 = _compile_arm64_elf(read_x1_src, "read_x1", d)
            forged_init = [_r_var(1), _r_const(0)] + [_r_var(k + 1) for k in range(2, 8)]
            rx1_forged = build_stage13_arm64_bundle(
                eb_rx1, sym_rx1, 1, _r_rng(1, 0, 10), _r_const(0), {},
                init_regs_override=forged_init,
            )
            cases.append(("atk21_arm64_read_before_write_forged_x1", rx1_forged[0], rx1_forged[1], rx1_forged[2], 0))

            # Attack 22 (isolated global `frame_id > si` guard): Append a disconnected valid `RET` state
            # (no incoming edges!) at index `old_n`: first verify `frame_id == 0` PASSES (1), then
            # mutate ONLY `frame_id -> old_n + 1 (> si)` and verify it FAILS (0)!
            def _append_disconnected_ret(bb_in, meta_in, fid_val):
                pb_off = meta_in["prog_off"]
                st_off = meta_in["states_off"]
                sm_in = meta_in["smeta"]
                old_n = sm_in["n_states"]
                old_rows_off = sm_in["rows_off"]
                ret_nd = next(n for n in sm_in["nodes"] if n["kind"] == 0 and meta_in["insns"][n["pc"]][0] == 12)
                ret_hdr = list(struct.unpack_from("<16I", bb_in, st_off + ret_nd["si"] * 64))
                ret_hdr[13] = fid_val
                new_n = old_n + 1
                new_rows_off = new_n * 64
                new_sb = bytearray(new_rows_off)
                new_sb[:old_n * 64] = bb_in[st_off:st_off + old_n * 64]
                struct.pack_into("<16I", new_sb, old_n * 64, *ret_hdr)
                new_sb.extend(bb_in[st_off + old_rows_off:])
                new_bb = bytearray(bb_in[:st_off]) + new_sb
                struct.pack_into("<I", new_bb, 12, len(new_sb))
                struct.pack_into("<I", new_bb, pb_off + 12, new_n)
                struct.pack_into("<I", new_bb, pb_off + 24, new_rows_off)
                return bytes(new_bb)

            bb_disc_ok = _append_disconnected_ret(bb_b, meta_b, 0)
            bb_disc_bad = _append_disconnected_ret(bb_b, meta_b, sm["n_states"] + 1)
            cases.append(("pos_disconnected_ret_frame_ok", eb_b, bb_disc_ok, cb_b, 1))
            cases.append(("atk22_isolated_global_frame_id_gt_si", eb_b, bb_disc_bad, cb_b, 0))

            # Attacks 23a/b/c: Non-zero reserved words `+56` & `+60` on normal (`kind==0`) and `+60` on arrival (`kind==1`)
            b23a = bytearray(bb_b)
            struct.pack_into("<I", b23a, s_off + si_back * 64 + 60, 1)
            cases.append(("atk23a_arrival_nonzero_rsv1", eb_b, bytes(b23a), cb_b, 0))
            b23b = bytearray(bb_b)
            struct.pack_into("<I", b23b, s_off + 0 * 64 + 56, 1)
            cases.append(("atk23b_normal_nonzero_rsv0", eb_b, bytes(b23b), cb_b, 0))
            b23c = bytearray(bb_b)
            struct.pack_into("<I", b23c, s_off + 0 * 64 + 60, 1)
            cases.append(("atk23c_normal_nonzero_rsv1", eb_b, bytes(b23c), cb_b, 0))

            # Attack 24: Raw AArch64 `.text` loop-body tamper (`add x8, x8, #2` = `0x91000908` -> `add x8, x8, #3` = `0x91000d08`)
            e24 = bytearray(arm_dbl_loop[0])
            p_ad = ode_audit.parse_elf64(arm_dbl_loop[0])
            ad_tsec = p_ad["by_name"][".text"][0]
            ad_sym = next(s for s in p_ad["symbols"] if s["name"] == sym_a_dbl)
            w_off = ad_tsec["offset"] + ad_sym["value"] + 4 * 4
            self.assertEqual(struct.unpack_from("<I", e24, w_off)[0], 0x91000908)
            struct.pack_into("<I", e24, w_off, 0x91000D08)
            cases.append(("atk24_tamper_arm64_loop_body_text", bytes(e24), arm_dbl_loop[1], arm_dbl_loop[2], 0))

            # Attacks 25 & 26: Asymmetric `cert_off != 0` half-cert swap (`c0 <-> c1`)
            c25 = bytearray(x86_dm_farkas[2])
            struct.pack_into("<I", c25, fk_cert_off, fk_c1)
            cases.append(("atk25_asymmetric_reg_farkas_bad_c0", x86_dm_farkas[0], x86_dm_farkas[1], bytes(c25), 0))
            c26 = bytearray(x86_dm_farkas[2])
            struct.pack_into("<I", c26, fk_cert_off + 4, fk_c0)
            cases.append(("atk26_asymmetric_reg_farkas_bad_c1", x86_dm_farkas[0], x86_dm_farkas[1], bytes(c26), 0))

            # Attack 27 (isolated `v_place_term` measure-row bounds check): Corrupt ONLY `states[hi_loop].meas_row`
            # to out-of-bounds `0xFFFFF` while every other field/edge/cert stays 100% valid!
            b27 = bytearray(bb_b)
            struct.pack_into("<I", b27, s_off + hi_loop * 64 + 48, 0xFFFFF)
            cases.append(("atk27_isolated_bad_meas_row_oob", eb_b, bytes(b27), cb_b, 0))

            # Attack 28: AArch64 ELF64 security parity — clear `SHF_ALLOC` on `.text` section header
            e28 = bytearray(arm_add_loop[0])
            p_aa = ode_audit.parse_elf64(arm_add_loop[0])
            shoff = struct.unpack_from("<Q", e28, 40)[0]
            t_idx = p_aa["by_name"][".text"][0]["idx"]
            flags_off = shoff + t_idx * 64 + 8
            old_flags = struct.unpack_from("<Q", e28, flags_off)[0]
            self.assertEqual(old_flags & 2, 2)
            struct.pack_into("<Q", e28, flags_off, old_flags & ~2)
            cases.append(("atk28_arm64_elf_clear_shf_alloc", bytes(e28), arm_add_loop[1], arm_add_loop[2], 0))

            # Execute ALL 46 cases natively on real host silicon!
            if IS_LINUX_X86:
                out_str = _run_native_cases(objs["x86_64"], syms["x86_64"], cases, d)
            elif IS_MAC_ARM:
                out_str = _run_native_cases(objs["arm64"], syms["arm64"], cases, d)
            else:
                self.skipTest("host platform not Linux x86-64 or macOS arm64")

            print(out_str, file=sys.stderr)
            self.assertIn(f"STAGE13_NATIVE {len(cases)}/{len(cases)} fails=0", out_str)


if __name__ == "__main__":
    unittest.main()
