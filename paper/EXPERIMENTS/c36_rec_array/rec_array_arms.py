#!/usr/bin/env python3
"""Three-arm `[N]Rec` layout elaborator for Crucible 36 (`parallel`, `soa`, `aos`).

All three arms compile down to standard Ode 2.0 `FileAst` with zero verifier
changes and produce identical 52-char BLAKE3-256 Accord contract IDs on any
arm-neutral exported contract:

  - `parallel`: live Ode 2.0 verbatim (separate parallel local arrays).
  - `soa`:      local `var t: [N]Rec` and `[N]Rec`-returning `spec fn`s lowered
                to Structure-of-Arrays (one contiguous `[N]T_f` array per field).
  - `aos`:      local `var t: [N]Rec` and `[N]Rec`-returning `spec fn`s lowered
                to contiguous Array-of-Structures (one `[K*N]T` array for
                homogeneous `K`-field records, or one `[S*N]u8` byte array for
                heterogeneous records of natural byte stride `S`).
"""
from __future__ import annotations

import copy
from dataclasses import dataclass
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
LANG_DIR = ROOT / "lang"
if str(LANG_DIR) not in sys.path:
    sys.path.insert(0, str(LANG_DIR))

import ode2_parse as P

ARMS = ("parallel", "soa", "aos")
_INT_BYTES = {"u8": 1, "u16": 2, "u32": 4, "u64": 8}


@dataclass
class FieldSpec:
    name: str
    ty: P.TypeRef
    int_name: str
    width: int
    vartime: bool
    index: int
    byte_off: int


@dataclass
class RecLayout:
    name: str
    fields: list[FieldSpec]
    field_map: dict[str, FieldSpec]
    homogeneous: bool
    elem_int: str | None
    elem_vt: bool
    stride: int


def _analyze_records(ast: P.FileAst) -> dict[str, RecLayout]:
    out: dict[str, RecLayout] = {}
    for item in ast.items:
        if not isinstance(item, P.StructDecl) or item.idx_params:
            continue
        fspecs: list[FieldSpec] = []
        ok = True
        off = 0
        max_align = 1
        for idx, fl in enumerate(item.fields):
            b = fl.ty.base
            if not isinstance(b, P.IntType) or b.name not in _INT_BYTES:
                ok = False
                break
            w = _INT_BYTES[b.name]
            max_align = max(max_align, w)
            off = (off + w - 1) // w * w
            fspecs.append(FieldSpec(
                name=fl.name, ty=fl.ty, int_name=b.name, width=w,
                vartime=bool(fl.ty.trace), index=idx, byte_off=off,
            ))
            off += w
        if not ok or not fspecs:
            continue
        stride_bytes = (off + max_align - 1) // max_align * max_align
        widths = {f.int_name for f in fspecs}
        vts = {f.vartime for f in fspecs}
        homog = (len(widths) == 1 and len(vts) == 1)
        out[item.name] = RecLayout(
            name=item.name,
            fields=fspecs,
            field_map={f.name: f for f in fspecs},
            homogeneous=homog,
            elem_int=fspecs[0].int_name if homog else None,
            elem_vt=fspecs[0].vartime if homog else any(f.vartime for f in fspecs),
            stride=len(fspecs) if homog else stride_bytes,
        )
    return out


def _rec_array_type(ty: P.TypeRef, recs: dict[str, RecLayout]) -> tuple[RecLayout, int] | None:
    b = ty.base
    if isinstance(b, P.ArrayType) and isinstance(b.elem.base, P.NamedType):
        rl = recs.get(b.elem.base.name)
        if rl is not None and isinstance(b.length, P.IntLit) and b.length.value > 0:
            return rl, b.length.value
    return None


def _mul(k: int, expr, line: int):
    if k == 1:
        return copy.deepcopy(expr)
    if isinstance(expr, P.IntLit):
        return P.IntLit(k * expr.value, line)
    return P.BinExpr("*", P.IntLit(k, line), copy.deepcopy(expr), line)


def _add(expr, off: int, line: int):
    if off == 0:
        return copy.deepcopy(expr)
    if isinstance(expr, P.IntLit):
        return P.IntLit(expr.value + off, line)
    return P.BinExpr("+", copy.deepcopy(expr), P.IntLit(off, line), line)


def _aos_type(rl: RecLayout, n: int, line: int, *, for_spec: bool = False) -> P.TypeRef:
    iname = rl.elem_int if rl.homogeneous else "u8"
    el = P.TypeRef(base=P.IntType(iname, line=line), trace=(False if for_spec else rl.elem_vt), line=line)
    return P.TypeRef(base=P.ArrayType(elem=el, length=P.IntLit(rl.stride * n, line), line=line), line=line)


def _soa_field_type(f: FieldSpec, n: int, line: int, *, for_spec: bool = False) -> P.TypeRef:
    el = copy.deepcopy(f.ty)
    if for_spec:
        el.trace = False
    return P.TypeRef(base=P.ArrayType(elem=el, length=P.IntLit(n, line), line=line), line=line)


def _subst_var(expr, old: str, repl):
    if expr is None:
        return None
    if isinstance(expr, P.IdentExpr):
        return copy.deepcopy(repl) if expr.name == old else expr
    if isinstance(expr, (P.IntLit, P.BoolLit)):
        return copy.deepcopy(expr)
    if isinstance(expr, P.UnaryExpr):
        return P.UnaryExpr(expr.op, _subst_var(expr.expr, old, repl), expr.line)
    if isinstance(expr, P.BinExpr):
        return P.BinExpr(expr.op, _subst_var(expr.lhs, old, repl), _subst_var(expr.rhs, old, repl), expr.line, expr.bits)
    if isinstance(expr, P.CallExpr):
        callee = expr.callee if isinstance(expr.callee, P.IdentExpr) else _subst_var(expr.callee, old, repl)
        return P.CallExpr(callee, [_subst_var(a, old, repl) for a in expr.args], expr.line)
    if isinstance(expr, P.IndexExpr):
        return P.IndexExpr(_subst_var(expr.base, old, repl), _subst_var(expr.idx, old, repl), expr.line)
    if isinstance(expr, P.SliceExpr):
        return P.SliceExpr(_subst_var(expr.base, old, repl), _subst_var(expr.lo, old, repl), _subst_var(expr.hi, old, repl), expr.line)
    if isinstance(expr, P.FieldExpr):
        return P.FieldExpr(_subst_var(expr.base, old, repl), expr.field, expr.line)
    if isinstance(expr, P.IfExpr):
        eb = _subst_var(expr.else_blk, old, repl) if isinstance(expr.else_blk, P.IfExpr) else _subst_block(expr.else_blk, old, repl)
        return P.IfExpr(_subst_var(expr.cond, old, repl), _subst_block(expr.then_blk, old, repl), eb, expr.line)
    if isinstance(expr, P.CompExpr):
        lo = _subst_var(expr.lo, old, repl)
        hi = _subst_var(expr.hi, old, repl)
        body = expr.body if expr.var == old else _subst_var(expr.body, old, repl)
        return P.CompExpr(body, expr.var, lo, hi, expr.line)
    if isinstance(expr, P.ListExpr):
        return P.ListExpr([_subst_var(e, old, repl) for e in expr.elems], expr.line)
    if isinstance(expr, P.WithExpr):
        return P.WithExpr(_subst_var(expr.base, old, repl), [(_subst_var(k, old, repl), _subst_var(v, old, repl)) for k, v in expr.puts], expr.line)
    if isinstance(expr, P.StructLitExpr):
        return P.StructLitExpr(expr.name, [(k, _subst_var(v, old, repl)) for k, v in expr.fields], expr.line)
    if isinstance(expr, P.OldExpr):
        return P.OldExpr(_subst_var(expr.expr, old, repl), expr.line)
    return copy.deepcopy(expr)


def _subst_block(blk: P.Block, old: str, repl) -> P.Block:
    stmts = []
    shadowed = False
    for st in blk.stmts:
        if isinstance(st, P.LetStmt):
            stmts.append(P.LetStmt(st.name, st.ty, st.expr if shadowed else _subst_var(st.expr, old, repl), st.storage, st.line))
            if st.name == old:
                shadowed = True
        elif isinstance(st, P.ExprStmt):
            stmts.append(P.ExprStmt(st.expr if shadowed else _subst_var(st.expr, old, repl), st.line))
        else:
            stmts.append(copy.deepcopy(st))
    tail = blk.tail_expr if shadowed else _subst_var(blk.tail_expr, old, repl)
    return P.Block(stmts, tail, blk.line)


def _cast(int_name: str, expr, line: int):
    return P.CallExpr(P.IdentExpr(int_name, line), [expr], line)


def _byte_of(expr, byte_idx: int, line: int):
    if byte_idx == 0:
        return _cast("u8", P.BinExpr("%", expr, P.IntLit(256, line), line), line)
    div = P.BinExpr("/", expr, P.IntLit(256 ** byte_idx, line), line)
    return _cast("u8", P.BinExpr("%", div, P.IntLit(256, line), line), line)


def _aos_read_expr(base_expr, idx_expr, rl: RecLayout, fl: FieldSpec, line: int, *, in_spec: bool):
    if rl.homogeneous:
        return P.IndexExpr(copy.deepcopy(base_expr), _add(_mul(rl.stride, idx_expr, line), fl.index, line), line)
    boff = _add(_mul(rl.stride, idx_expr, line), fl.byte_off, line)
    if fl.width == 1:
        return P.IndexExpr(copy.deepcopy(base_expr), boff, line)
    if fl.width == 4 and fl.byte_off % 4 == 0 and rl.stride % 4 == 0 and not in_spec:
        return P.CallExpr(P.FieldExpr(copy.deepcopy(base_expr), "u32", line), [boff], line)
    term = _cast("u64", P.IndexExpr(copy.deepcopy(base_expr), boff, line), line)
    for b in range(1, fl.width):
        bi = P.IndexExpr(copy.deepcopy(base_expr), _add(boff, b, line), line)
        shifted = P.BinExpr("*", _cast("u64", bi, line), P.IntLit(256 ** b, line), line) if in_spec else P.BinExpr("<<", _cast("u64", bi, line), P.IntLit(8 * b, line), line)
        term = P.BinExpr("+", term, shifted, line)
    return _cast(fl.int_name, term, line)


def _aos_write_stmts(base_name: str, idx_expr, rl: RecLayout, fl: FieldSpec, val_expr, line: int) -> list:
    if rl.homogeneous:
        slot = P.IndexExpr(P.IdentExpr(base_name, line), _add(_mul(rl.stride, idx_expr, line), fl.index, line), line)
        return [P.AssignStmt(slot, val_expr, line)]
    boff = _add(_mul(rl.stride, idx_expr, line), fl.byte_off, line)
    if fl.width == 1:
        return [P.AssignStmt(P.IndexExpr(P.IdentExpr(base_name, line), boff, line), val_expr, line)]
    if fl.width == 4 and fl.byte_off % 4 == 0 and rl.stride % 4 == 0:
        return [P.AssignStmt(P.CallExpr(P.FieldExpr(P.IdentExpr(base_name, line), "u32", line), [boff], line), val_expr, line)]
    tmp = f"__aos_v_{line}_{fl.name}"
    stmts: list = [P.LetStmt(tmp, None, val_expr, None, line)]
    for b in range(fl.width):
        if b == 0:
            bv = _cast("u8", P.BinExpr("&", P.IdentExpr(tmp, line), P.IntLit(255, line), line), line)
        else:
            bv = _cast("u8", P.BinExpr("&", P.BinExpr(">>", P.IdentExpr(tmp, line), P.IntLit(8 * b, line), line), P.IntLit(255, line), line), line)
        stmts.append(P.AssignStmt(P.IndexExpr(P.IdentExpr(base_name, line), _add(boff, b, line), line), bv, line))
    return stmts


def _aos_comp(comp: P.CompExpr, rl: RecLayout, n: int) -> P.CompExpr:
    assert isinstance(comp.body, P.StructLitExpr) and comp.body.name == rl.name
    fmap = dict(comp.body.fields)
    ln = comp.line
    j = comp.var
    j_div = P.BinExpr("/", P.IdentExpr(j, ln), P.IntLit(rl.stride, ln), ln)
    j_mod = P.BinExpr("%", P.IdentExpr(j, ln), P.IntLit(rl.stride, ln), ln)
    slots: list[tuple[int, object]] = []
    if rl.homogeneous:
        for fl in rl.fields:
            slots.append((fl.index, _subst_var(fmap[fl.name], j, j_div)))
    else:
        for fl in rl.fields:
            fe = _subst_var(fmap[fl.name], j, j_div)
            for b in range(fl.width):
                slots.append((fl.byte_off + b, fe if fl.width == 1 else _byte_of(fe, b, ln)))
    slot_map = dict(slots)
    cur = slot_map.get(rl.stride - 1, P.IntLit(0, ln))
    for k in range(rl.stride - 2, -1, -1):
        val = slot_map.get(k, P.IntLit(0, ln))
        cur = P.IfExpr(
            cond=P.BinExpr("==", copy.deepcopy(j_mod), P.IntLit(k, ln), ln),
            then_blk=P.Block([], val, ln),
            else_blk=P.Block([], cur, ln) if not isinstance(cur, P.IfExpr) else cur,
            line=ln,
        )
    return P.CompExpr(body=cur, var=j, lo=P.IntLit(0, ln), hi=P.IntLit(rl.stride * n, ln), line=ln)


def _aos_with(we: P.WithExpr, rl: RecLayout) -> P.WithExpr:
    ln = we.line
    new_puts = []
    for idx_e, val_e in we.puts:
        if isinstance(val_e, P.StructLitExpr) and val_e.name == rl.name:
            fmap = dict(val_e.fields)
            if rl.homogeneous:
                for fl in rl.fields:
                    new_puts.append((_add(_mul(rl.stride, idx_e, ln), fl.index, ln), fmap[fl.name]))
            else:
                for fl in rl.fields:
                    fe = fmap[fl.name]
                    for b in range(fl.width):
                        new_puts.append((
                            _add(_mul(rl.stride, idx_e, ln), fl.byte_off + b, ln),
                            fe if fl.width == 1 else _byte_of(fe, b, ln),
                        ))
        else:
            new_puts.append((idx_e, val_e))
    return P.WithExpr(we.base, new_puts, ln)


def _rewrite_soa(ast: P.FileAst, recs: dict[str, RecLayout]) -> P.FileAst:
    rec_sfns: dict[str, tuple[RecLayout, int]] = {}
    for it in ast.items:
        if isinstance(it, P.SpecFnDecl):
            ra = _rec_array_type(it.ret_ty, recs)
            if ra is not None:
                rec_sfns[it.name] = ra

    def rw_spec_expr(e, rec_params: dict[str, tuple[RecLayout, int]], target_field: str | None = None):
        if e is None:
            return None
        if isinstance(e, P.FieldExpr) and isinstance(e.base, P.IndexExpr):
            ib = e.base.base
            idx = rw_spec_expr(e.base.idx, rec_params)
            if isinstance(ib, P.IdentExpr) and ib.name in rec_params:
                return P.IndexExpr(P.IdentExpr(f"{ib.name}__{e.field}", e.line), idx, e.line)
            if isinstance(ib, P.CallExpr) and isinstance(ib.callee, P.IdentExpr) and ib.callee.name in rec_sfns:
                new_args = []
                for a in ib.args:
                    if isinstance(a, P.IdentExpr) and a.name in rec_params:
                        rl_a, _ = rec_params[a.name]
                        new_args.extend(P.IdentExpr(f"{a.name}__{f.name}", a.line) for f in rl_a.fields)
                    else:
                        new_args.append(rw_spec_expr(a, rec_params))
                return P.IndexExpr(P.CallExpr(P.IdentExpr(f"{ib.callee.name}__{e.field}", ib.line), new_args, ib.line), idx, e.line)
        if isinstance(e, P.CompExpr) and isinstance(e.body, P.StructLitExpr) and target_field is not None:
            fmap = dict(e.body.fields)
            return P.CompExpr(rw_spec_expr(fmap[target_field], rec_params), e.var, rw_spec_expr(e.lo, rec_params), rw_spec_expr(e.hi, rec_params), e.line)
        if isinstance(e, P.WithExpr) and target_field is not None:
            base = rw_spec_expr(e.base, rec_params, target_field)
            puts = []
            for k, v in e.puts:
                kv = rw_spec_expr(k, rec_params)
                if isinstance(v, P.StructLitExpr):
                    puts.append((kv, rw_spec_expr(dict(v.fields)[target_field], rec_params)))
                else:
                    puts.append((kv, rw_spec_expr(v, rec_params)))
            return P.WithExpr(base, puts, e.line)
        if isinstance(e, P.IdentExpr) and e.name in rec_params and target_field is not None:
            return P.IdentExpr(f"{e.name}__{target_field}", e.line)
        if isinstance(e, P.CallExpr) and isinstance(e.callee, P.IdentExpr) and e.callee.name in rec_sfns and target_field is not None:
            new_args = []
            for a in e.args:
                if isinstance(a, P.IdentExpr) and a.name in rec_params:
                    rl_a, _ = rec_params[a.name]
                    new_args.extend(P.IdentExpr(f"{a.name}__{f.name}", a.line) for f in rl_a.fields)
                else:
                    new_args.append(rw_spec_expr(a, rec_params))
            return P.CallExpr(P.IdentExpr(f"{e.callee.name}__{target_field}", e.line), new_args, e.line)
        if isinstance(e, P.IfExpr):
            eb = rw_spec_expr(e.else_blk, rec_params, target_field) if isinstance(e.else_blk, P.IfExpr) else rw_spec_block(e.else_blk, rec_params, target_field)
            return P.IfExpr(rw_spec_expr(e.cond, rec_params), rw_spec_block(e.then_blk, rec_params, target_field), eb, e.line)
        if isinstance(e, P.UnaryExpr):
            return P.UnaryExpr(e.op, rw_spec_expr(e.expr, rec_params), e.line)
        if isinstance(e, P.BinExpr):
            return P.BinExpr(e.op, rw_spec_expr(e.lhs, rec_params), rw_spec_expr(e.rhs, rec_params), e.line, e.bits)
        if isinstance(e, P.CallExpr):
            return P.CallExpr(e.callee, [rw_spec_expr(a, rec_params) for a in e.args], e.line)
        if isinstance(e, P.IndexExpr):
            return P.IndexExpr(rw_spec_expr(e.base, rec_params), rw_spec_expr(e.idx, rec_params), e.line)
        if isinstance(e, P.SliceExpr):
            return P.SliceExpr(rw_spec_expr(e.base, rec_params), rw_spec_expr(e.lo, rec_params), rw_spec_expr(e.hi, rec_params), e.line)
        if isinstance(e, P.FieldExpr):
            return P.FieldExpr(rw_spec_expr(e.base, rec_params), e.field, e.line)
        if isinstance(e, P.CompExpr):
            return P.CompExpr(rw_spec_expr(e.body, rec_params), e.var, rw_spec_expr(e.lo, rec_params), rw_spec_expr(e.hi, rec_params), e.line)
        if isinstance(e, P.ListExpr):
            return P.ListExpr([rw_spec_expr(x, rec_params) for x in e.elems], e.line)
        return copy.deepcopy(e)

    def rw_spec_block(blk: P.Block, rec_params: dict[str, tuple[RecLayout, int]], target_field: str | None = None) -> P.Block:
        cur = dict(rec_params)
        stmts = []
        for st in blk.stmts:
            if isinstance(st, P.LetStmt):
                if isinstance(st.expr, P.CallExpr) and isinstance(st.expr.callee, P.IdentExpr) and st.expr.callee.name in rec_sfns:
                    rl_l, n_l = rec_sfns[st.expr.callee.name]
                    for fl in rl_l.fields:
                        stmts.append(P.LetStmt(f"{st.name}__{fl.name}", None, rw_spec_expr(st.expr, cur, fl.name), st.storage, st.line))
                    cur[st.name] = (rl_l, n_l)
                else:
                    stmts.append(P.LetStmt(st.name, st.ty, rw_spec_expr(st.expr, cur), st.storage, st.line))
            elif isinstance(st, P.ExprStmt):
                stmts.append(P.ExprStmt(rw_spec_expr(st.expr, cur), st.line))
        return P.Block(stmts, rw_spec_expr(blk.tail_expr, cur, target_field), blk.line)

    def rw_inv_list(invs: list, local_recs: dict[str, tuple[RecLayout, int]]) -> list:
        out = []
        for inv in invs:
            if isinstance(inv, P.BinExpr) and inv.op == "==":
                lhs, rhs = inv.lhs, inv.rhs
                if isinstance(lhs, P.SliceExpr) and isinstance(lhs.base, P.FieldExpr) and isinstance(lhs.base.base, P.IdentExpr) and lhs.base.base.name in local_recs:
                    nm, fl = lhs.base.base.name, lhs.base.field
                    out.append(P.BinExpr("==", P.SliceExpr(P.IdentExpr(f"{nm}__{fl}", lhs.line), rw_spec_expr(lhs.lo, {}), rw_spec_expr(lhs.hi, {}), lhs.line), rw_spec_expr(rhs, {}), inv.line))
                    continue
                if isinstance(lhs, P.FieldExpr) and isinstance(lhs.base, P.IdentExpr) and lhs.base.name in local_recs:
                    nm, fl = lhs.base.name, lhs.field
                    out.append(P.BinExpr("==", P.IdentExpr(f"{nm}__{fl}", lhs.line), rw_spec_expr(rhs, {}), inv.line))
                    continue
                if isinstance(lhs, P.SliceExpr) and isinstance(lhs.base, P.IdentExpr) and lhs.base.name in local_recs:
                    rl, _ = local_recs[lhs.base.name]
                    nm = lhs.base.name
                    for fl in rl.fields:
                        r2 = P.SliceExpr(rw_spec_expr(rhs.base, {}, fl.name), rw_spec_expr(rhs.lo, {}), rw_spec_expr(rhs.hi, {}), rhs.line) if isinstance(rhs, P.SliceExpr) else rw_spec_expr(rhs, {}, fl.name)
                        out.append(P.BinExpr("==", P.SliceExpr(P.IdentExpr(f"{nm}__{fl.name}", lhs.line), rw_spec_expr(lhs.lo, {}), rw_spec_expr(lhs.hi, {}), lhs.line), r2, inv.line))
                    continue
                if isinstance(lhs, P.IdentExpr) and lhs.name in local_recs:
                    rl, _ = local_recs[lhs.name]
                    for fl in rl.fields:
                        out.append(P.BinExpr("==", P.IdentExpr(f"{lhs.name}__{fl.name}", lhs.line), rw_spec_expr(rhs, {}, fl.name), inv.line))
                    continue
            out.append(rw_spec_expr(inv, {}))
        return out

    def rw_code_expr(e, local_recs: dict[str, tuple[RecLayout, int]]):
        if e is None:
            return None
        if isinstance(e, P.FieldExpr) and isinstance(e.base, P.IndexExpr) and isinstance(e.base.base, P.IdentExpr) and e.base.base.name in local_recs:
            return P.IndexExpr(P.IdentExpr(f"{e.base.base.name}__{e.field}", e.line), rw_code_expr(e.base.idx, local_recs), e.line)
        if isinstance(e, P.UnaryExpr):
            return P.UnaryExpr(e.op, rw_code_expr(e.expr, local_recs), e.line)
        if isinstance(e, P.BinExpr):
            return P.BinExpr(e.op, rw_code_expr(e.lhs, local_recs), rw_code_expr(e.rhs, local_recs), e.line, e.bits)
        if isinstance(e, P.CallExpr):
            return P.CallExpr(e.callee, [rw_code_expr(a, local_recs) for a in e.args], e.line)
        if isinstance(e, P.IndexExpr):
            return P.IndexExpr(rw_code_expr(e.base, local_recs), rw_code_expr(e.idx, local_recs), e.line)
        if isinstance(e, P.FieldExpr):
            return P.FieldExpr(rw_code_expr(e.base, local_recs), e.field, e.line)
        if isinstance(e, P.RefExpr):
            return P.RefExpr(e.mode, rw_code_expr(e.expr, local_recs), e.line)
        return copy.deepcopy(e)

    def rw_code_block(blk: P.Block, local_recs: dict[str, tuple[RecLayout, int]]) -> P.Block:
        cur = dict(local_recs)
        stmts = []
        for st in blk.stmts:
            if isinstance(st, P.VarStmt):
                ra = _rec_array_type(st.ty, recs)
                if ra is not None:
                    rl, n = ra
                    cur[st.name] = (rl, n)
                    for fl in rl.fields:
                        stmts.append(P.VarStmt(f"{st.name}__{fl.name}", _soa_field_type(fl, n, st.line), None, st.storage, st.line))
                else:
                    stmts.append(P.VarStmt(st.name, st.ty, rw_code_expr(st.init, cur), st.storage, st.line))
            elif isinstance(st, P.LetStmt):
                stmts.append(P.LetStmt(st.name, st.ty, rw_code_expr(st.expr, cur), st.storage, st.line))
            elif isinstance(st, P.AssignStmt):
                stmts.append(P.AssignStmt(rw_code_expr(st.target, cur), rw_code_expr(st.expr, cur), st.line))
            elif isinstance(st, P.ForStmt):
                stmts.append(P.ForStmt(st.var, rw_code_expr(st.lo, cur), rw_code_expr(st.hi, cur), st.step, rw_inv_list(st.invariants, cur), st.decreases, rw_code_block(st.body, cur), st.line))
            elif isinstance(st, P.WhileStmt):
                stmts.append(P.WhileStmt(rw_code_expr(st.cond, cur), rw_inv_list(st.invariants, cur), st.decreases, rw_code_block(st.body, cur), st.line))
            elif isinstance(st, P.IfStmt):
                eb = rw_code_block(st.else_blk, cur) if isinstance(st.else_blk, P.Block) else None
                stmts.append(P.IfStmt(rw_code_expr(st.cond, cur), rw_code_block(st.then_blk, cur), eb, st.line))
            elif isinstance(st, P.ReturnStmt):
                stmts.append(P.ReturnStmt(rw_code_expr(st.expr, cur), st.line))
            elif isinstance(st, P.ExprStmt):
                stmts.append(P.ExprStmt(rw_code_expr(st.expr, cur), st.line))
            else:
                stmts.append(copy.deepcopy(st))
        return P.Block(stmts, rw_code_expr(blk.tail_expr, cur), blk.line)

    new_items = []
    for it in ast.items:
        if isinstance(it, P.SpecFnDecl):
            ra = _rec_array_type(it.ret_ty, recs)
            rec_ps: dict[str, tuple[RecLayout, int]] = {}
            new_ps = []
            for p in it.params:
                pra = _rec_array_type(p.ty, recs)
                if pra is not None:
                    rec_ps[p.name] = pra
                    rl_p, n_p = pra
                    for fl in rl_p.fields:
                        new_ps.append(P.Param(f"{p.name}__{fl.name}", _soa_field_type(fl, n_p, p.line, for_spec=True), p.comptime, p.storage, p.line))
                else:
                    new_ps.append(p)
            if ra is not None:
                rl, n = ra
                for fl in rl.fields:
                    new_items.append(P.SpecFnDecl(
                        name=f"{it.name}__{fl.name}", idx_params=it.idx_params, params=new_ps,
                        ret_ty=_soa_field_type(fl, n, it.line, for_spec=True), decreases=it.decreases,
                        body=rw_spec_block(it.body, rec_ps, fl.name), line=it.line,
                    ))
            else:
                new_items.append(P.SpecFnDecl(
                    name=it.name, idx_params=it.idx_params, params=new_ps,
                    ret_ty=it.ret_ty, decreases=it.decreases,
                    body=rw_spec_block(it.body, rec_ps, None), line=it.line,
                ))
        elif isinstance(it, P.FnDecl):
            it2 = copy.deepcopy(it)
            if isinstance(it2.body, P.Block):
                it2.body = rw_code_block(it2.body, {})
            new_items.append(it2)
        else:
            new_items.append(it)
    return P.FileAst(ast.uses, new_items, ast.src)


def _rewrite_aos(ast: P.FileAst, recs: dict[str, RecLayout]) -> P.FileAst:
    rec_sfns: dict[str, tuple[RecLayout, int]] = {}
    for it in ast.items:
        if isinstance(it, P.SpecFnDecl):
            ra = _rec_array_type(it.ret_ty, recs)
            if ra is not None:
                rec_sfns[it.name] = ra

    def rw_spec_expr(e, rec_vars: dict[str, tuple[RecLayout, int]]):
        if e is None:
            return None
        if isinstance(e, P.FieldExpr) and isinstance(e.base, P.IndexExpr):
            ib = e.base.base
            idx = rw_spec_expr(e.base.idx, rec_vars)
            rl = None
            if isinstance(ib, P.IdentExpr) and ib.name in rec_vars:
                rl = rec_vars[ib.name][0]
            elif isinstance(ib, P.CallExpr) and isinstance(ib.callee, P.IdentExpr) and ib.callee.name in rec_sfns:
                rl = rec_sfns[ib.callee.name][0]
            if rl is not None and e.field in rl.field_map:
                return _aos_read_expr(rw_spec_expr(ib, rec_vars), idx, rl, rl.field_map[e.field], e.line, in_spec=True)
        if isinstance(e, P.CompExpr) and isinstance(e.body, P.StructLitExpr) and e.body.name in recs:
            rl = recs[e.body.name]
            assert isinstance(e.hi, P.IntLit)
            e2 = P.CompExpr(
                P.StructLitExpr(e.body.name, [(k, rw_spec_expr(v, rec_vars)) for k, v in e.body.fields], e.body.line),
                e.var, rw_spec_expr(e.lo, rec_vars), rw_spec_expr(e.hi, rec_vars), e.line,
            )
            return _aos_comp(e2, rl, e.hi.value)
        if isinstance(e, P.WithExpr) and e.puts and isinstance(e.puts[0][1], P.StructLitExpr) and e.puts[0][1].name in recs:
            rl = recs[e.puts[0][1].name]
            e2 = P.WithExpr(
                rw_spec_expr(e.base, rec_vars),
                [(rw_spec_expr(k, rec_vars), P.StructLitExpr(v.name, [(fk, rw_spec_expr(fv, rec_vars)) for fk, fv in v.fields], v.line)) for k, v in e.puts],
                e.line,
            )
            return _aos_with(e2, rl)
        if isinstance(e, P.IfExpr):
            eb = rw_spec_expr(e.else_blk, rec_vars) if isinstance(e.else_blk, P.IfExpr) else rw_spec_block(e.else_blk, rec_vars)
            return P.IfExpr(rw_spec_expr(e.cond, rec_vars), rw_spec_block(e.then_blk, rec_vars), eb, e.line)
        if isinstance(e, P.UnaryExpr):
            return P.UnaryExpr(e.op, rw_spec_expr(e.expr, rec_vars), e.line)
        if isinstance(e, P.BinExpr):
            return P.BinExpr(e.op, rw_spec_expr(e.lhs, rec_vars), rw_spec_expr(e.rhs, rec_vars), e.line, e.bits)
        if isinstance(e, P.CallExpr):
            return P.CallExpr(e.callee, [rw_spec_expr(a, rec_vars) for a in e.args], e.line)
        if isinstance(e, P.IndexExpr):
            return P.IndexExpr(rw_spec_expr(e.base, rec_vars), rw_spec_expr(e.idx, rec_vars), e.line)
        if isinstance(e, P.SliceExpr):
            return P.SliceExpr(rw_spec_expr(e.base, rec_vars), rw_spec_expr(e.lo, rec_vars), rw_spec_expr(e.hi, rec_vars), e.line)
        if isinstance(e, P.FieldExpr):
            return P.FieldExpr(rw_spec_expr(e.base, rec_vars), e.field, e.line)
        if isinstance(e, P.CompExpr):
            return P.CompExpr(rw_spec_expr(e.body, rec_vars), e.var, rw_spec_expr(e.lo, rec_vars), rw_spec_expr(e.hi, rec_vars), e.line)
        if isinstance(e, P.ListExpr):
            return P.ListExpr([rw_spec_expr(x, rec_vars) for x in e.elems], e.line)
        return copy.deepcopy(e)

    def rw_spec_block(blk: P.Block, rec_vars: dict[str, tuple[RecLayout, int]]) -> P.Block:
        cur = dict(rec_vars)
        stmts = []
        for st in blk.stmts:
            if isinstance(st, P.LetStmt):
                if isinstance(st.expr, P.CallExpr) and isinstance(st.expr.callee, P.IdentExpr) and st.expr.callee.name in rec_sfns:
                    cur[st.name] = rec_sfns[st.expr.callee.name]
                stmts.append(P.LetStmt(st.name, st.ty, rw_spec_expr(st.expr, cur), st.storage, st.line))
            elif isinstance(st, P.ExprStmt):
                stmts.append(P.ExprStmt(rw_spec_expr(st.expr, cur), st.line))
        return P.Block(stmts, rw_spec_expr(blk.tail_expr, cur), blk.line)

    def rw_inv_list(invs: list, local_recs: dict[str, tuple[RecLayout, int]]) -> list:
        out = []
        for inv in invs:
            if isinstance(inv, P.BinExpr) and inv.op == "==":
                lhs, rhs = inv.lhs, inv.rhs
                if isinstance(lhs, P.SliceExpr) and isinstance(lhs.base, P.IdentExpr) and lhs.base.name in local_recs:
                    rl, _ = local_recs[lhs.base.name]
                    nm = f"{lhs.base.name}__aos"
                    lo = _mul(rl.stride, rw_spec_expr(lhs.lo, {}), lhs.line)
                    hi = _mul(rl.stride, rw_spec_expr(lhs.hi, {}), lhs.line)
                    if isinstance(rhs, P.SliceExpr):
                        rlo = _mul(rl.stride, rw_spec_expr(rhs.lo, {}), rhs.line)
                        rhi = _mul(rl.stride, rw_spec_expr(rhs.hi, {}), rhs.line)
                        r2 = P.SliceExpr(rw_spec_expr(rhs.base, {}), rlo, rhi, rhs.line)
                    else:
                        r2 = rw_spec_expr(rhs, {})
                    out.append(P.BinExpr("==", P.SliceExpr(P.IdentExpr(nm, lhs.line), lo, hi, lhs.line), r2, inv.line))
                    continue
                if isinstance(lhs, P.IdentExpr) and lhs.name in local_recs:
                    nm = f"{lhs.name}__aos"
                    out.append(P.BinExpr("==", P.IdentExpr(nm, lhs.line), rw_spec_expr(rhs, {}), inv.line))
                    continue
            out.append(rw_spec_expr(inv, {}))
        return out

    def rw_code_expr(e, local_recs: dict[str, tuple[RecLayout, int]]):
        if e is None:
            return None
        if isinstance(e, P.FieldExpr) and isinstance(e.base, P.IndexExpr) and isinstance(e.base.base, P.IdentExpr) and e.base.base.name in local_recs:
            rl, _ = local_recs[e.base.base.name]
            fl = rl.field_map[e.field]
            return _aos_read_expr(P.IdentExpr(f"{e.base.base.name}__aos", e.line), rw_code_expr(e.base.idx, local_recs), rl, fl, e.line, in_spec=False)
        if isinstance(e, P.UnaryExpr):
            return P.UnaryExpr(e.op, rw_code_expr(e.expr, local_recs), e.line)
        if isinstance(e, P.BinExpr):
            return P.BinExpr(e.op, rw_code_expr(e.lhs, local_recs), rw_code_expr(e.rhs, local_recs), e.line, e.bits)
        if isinstance(e, P.CallExpr):
            return P.CallExpr(e.callee, [rw_code_expr(a, local_recs) for a in e.args], e.line)
        if isinstance(e, P.IndexExpr):
            return P.IndexExpr(rw_code_expr(e.base, local_recs), rw_code_expr(e.idx, local_recs), e.line)
        if isinstance(e, P.FieldExpr):
            return P.FieldExpr(rw_code_expr(e.base, local_recs), e.field, e.line)
        if isinstance(e, P.RefExpr):
            return P.RefExpr(e.mode, rw_code_expr(e.expr, local_recs), e.line)
        return copy.deepcopy(e)

    def rw_code_block(blk: P.Block, local_recs: dict[str, tuple[RecLayout, int]]) -> P.Block:
        cur = dict(local_recs)
        stmts = []
        for st in blk.stmts:
            if isinstance(st, P.VarStmt):
                ra = _rec_array_type(st.ty, recs)
                if ra is not None:
                    rl, n = ra
                    cur[st.name] = (rl, n)
                    stmts.append(P.VarStmt(f"{st.name}__aos", _aos_type(rl, n, st.line), None, st.storage, st.line))
                else:
                    stmts.append(P.VarStmt(st.name, st.ty, rw_code_expr(st.init, cur), st.storage, st.line))
            elif isinstance(st, P.LetStmt):
                stmts.append(P.LetStmt(st.name, st.ty, rw_code_expr(st.expr, cur), st.storage, st.line))
            elif isinstance(st, P.AssignStmt):
                t = st.target
                if isinstance(t, P.FieldExpr) and isinstance(t.base, P.IndexExpr) and isinstance(t.base.base, P.IdentExpr) and t.base.base.name in cur:
                    rl, _ = cur[t.base.base.name]
                    fl = rl.field_map[t.field]
                    stmts.extend(_aos_write_stmts(f"{t.base.base.name}__aos", rw_code_expr(t.base.idx, cur), rl, fl, rw_code_expr(st.expr, cur), st.line))
                else:
                    stmts.append(P.AssignStmt(rw_code_expr(t, cur), rw_code_expr(st.expr, cur), st.line))
            elif isinstance(st, P.ForStmt):
                stmts.append(P.ForStmt(st.var, rw_code_expr(st.lo, cur), rw_code_expr(st.hi, cur), st.step, rw_inv_list(st.invariants, cur), st.decreases, rw_code_block(st.body, cur), st.line))
            elif isinstance(st, P.WhileStmt):
                stmts.append(P.WhileStmt(rw_code_expr(st.cond, cur), rw_inv_list(st.invariants, cur), st.decreases, rw_code_block(st.body, cur), st.line))
            elif isinstance(st, P.IfStmt):
                eb = rw_code_block(st.else_blk, cur) if isinstance(st.else_blk, P.Block) else None
                stmts.append(P.IfStmt(rw_code_expr(st.cond, cur), rw_code_block(st.then_blk, cur), eb, st.line))
            elif isinstance(st, P.ReturnStmt):
                stmts.append(P.ReturnStmt(rw_code_expr(st.expr, cur), st.line))
            elif isinstance(st, P.ExprStmt):
                stmts.append(P.ExprStmt(rw_code_expr(st.expr, cur), st.line))
            else:
                stmts.append(copy.deepcopy(st))
        return P.Block(stmts, rw_code_expr(blk.tail_expr, cur), blk.line)

    new_items = []
    for it in ast.items:
        if isinstance(it, P.SpecFnDecl):
            ra = _rec_array_type(it.ret_ty, recs)
            rec_ps: dict[str, tuple[RecLayout, int]] = {}
            new_ps = []
            for p in it.params:
                pra = _rec_array_type(p.ty, recs)
                if pra is not None:
                    rec_ps[p.name] = pra
                    new_ps.append(P.Param(p.name, _aos_type(pra[0], pra[1], p.line, for_spec=True), p.comptime, p.storage, p.line))
                else:
                    new_ps.append(p)
            new_ret = _aos_type(ra[0], ra[1], it.line, for_spec=True) if ra is not None else it.ret_ty
            new_items.append(P.SpecFnDecl(
                name=it.name, idx_params=it.idx_params, params=new_ps,
                ret_ty=new_ret, decreases=it.decreases,
                body=rw_spec_block(it.body, rec_ps), line=it.line,
            ))
        elif isinstance(it, P.FnDecl):
            it2 = copy.deepcopy(it)
            if isinstance(it2.body, P.Block):
                it2.body = rw_code_block(it2.body, {})
            new_items.append(it2)
        else:
            new_items.append(it)
    return P.FileAst(ast.uses, new_items, ast.src)


def parse_arm(arm: str):
    """Return a `root_parser(text, src)` callable implementing `arm` (`parallel`, `soa`, or `aos`)."""
    if arm not in ARMS:
        raise ValueError(f"unknown arm: {arm}")
    if arm == "parallel":
        return P.parse_ode2

    def _parse(text: str, src: str = "<ode>") -> P.FileAst:
        ast = P.parse_ode2(text, src=src)
        recs = _analyze_records(ast)
        if not recs:
            return ast
        return _rewrite_soa(ast, recs) if arm == "soa" else _rewrite_aos(ast, recs)

    return _parse


def neutralize_diag(msg: str, arm: str) -> str:
    if arm == "soa":
        return re.sub(r"\b([A-Za-z_][A-Za-z0-9_]*)__([A-Za-z_][A-Za-z0-9_]*)\b", r"\1.\2", msg)
    if arm == "aos":
        return re.sub(r"\b([A-Za-z_][A-Za-z0-9_]*)__aos\b", r"\1", msg)
    return msg
