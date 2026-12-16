#!/usr/bin/env python3
"""Direct 1-to-1 lowering of typed Ode 2.0 modules (`TypedModule`) into:
  1. Pure Ode 2.0 `.ocl` contract declarations (`const`, `spec fn`, `contract`), and
  2. Direct `hl_ast` IR statement trees (or raw `for <arch> asm` line lists) for `ode_hl.HLLower`.

Zero pre-2.0 syntax is ever emitted or parsed anywhere in this module.
"""
import copy
import math
import hl_ast as H
from ode2_parse import (
    ConstDecl, StructDecl, SpecFnDecl, FnDecl, ContractDecl, ContractClause, Param, RetSpec,
    TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType,
    Block, LetStmt, VarStmt, AssignStmt, ExprStmt, IfStmt, ForStmt, WhileStmt, UnrollStmt,
    JoinStmt, BreakStmt, ContinueStmt, ReturnStmt, DropStmt, TargetBlockStmt, AsmBlockStmt,
    IntLit, BoolLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr,
    FieldExpr, IfExpr, CompExpr, ListExpr, StructLitExpr, RefExpr, OldExpr,
)
from ode2_proto import eval_const_int
from ode2_type import INT_BITS, INT_BYTES, type_byte_size, _base_struct_name, _is_trace_type
from ode2_ocl import format_type, format_expr, format_block_inline


class Ode2LowerErr(Exception):
    """Lowering error translating typed Ode 2.0 into `hl_ast` IR and Ode 2.0 `.ocl`."""


class DirectLowerer:
    def __init__(self, tm):
        self.tm = tm
        self.src = tm.file_ast.src
        self.extra_spec_fns = []     # synthesized `SpecFnDecl` strings in pure Ode 2.0 `.ocl`
        self._rd_helpers = set()     # widths in {2, 4, 8} needing `__ode2_rd_u{16,32,64}`
        self._comp_seq = 0
        self._fn_out_comp = {}       # (fn_name, out_name) -> (def_name, call_args_str, norm_body_str)
        self._inv_comp_cache = {}    # (fn_name, buf_name, norm_body_str, free_vs) -> (def_name, call_args_str)
        self._exported_spec_fns = self._compute_exported_spec_fns()

    def _resolve_spec_fn_key(self, callee, env_types=None):
        """Resolve an `IdentExpr` or `alias.name` `FieldExpr` callee to a key in `self.tm.spec_fns`."""
        if isinstance(callee, IdentExpr):
            if (env_types is None or callee.name not in env_types) and callee.name in self.tm.spec_fns:
                return callee.name
        elif isinstance(callee, FieldExpr) and isinstance(callee.base, IdentExpr):
            mmap = getattr(self.tm, "mod_maps", {}).get(callee.base.name)
            if isinstance(mmap, dict):
                mapped = mmap.get(callee.field)
                if isinstance(mapped, str) and mapped in self.tm.spec_fns:
                    return mapped
        return None

    def _compute_exported_spec_fns(self):
        """Transitive set of `spec fn` names reachable from exported (`extern "C"` or sole root)
        function contracts. Never rewrite their `.ocl` bodies so canonical Contract IDs never shift."""
        def _calls_in_expr(e, acc):
            if e is None:
                return
            if isinstance(e, CallExpr):
                sk = self._resolve_spec_fn_key(e.callee)
                if sk is not None:
                    acc.add(sk)
                _calls_in_expr(e.callee, acc)
                for a in e.args:
                    _calls_in_expr(a, acc)
            elif isinstance(e, BinExpr):
                _calls_in_expr(e.lhs, acc); _calls_in_expr(e.rhs, acc)
            elif isinstance(e, UnaryExpr):
                _calls_in_expr(e.expr, acc)
            elif isinstance(e, IndexExpr):
                _calls_in_expr(e.base, acc); _calls_in_expr(e.idx, acc)
            elif isinstance(e, SliceExpr):
                _calls_in_expr(e.base, acc); _calls_in_expr(e.lo, acc); _calls_in_expr(e.hi, acc)
            elif isinstance(e, FieldExpr):
                _calls_in_expr(e.base, acc)
            elif isinstance(e, IfExpr):
                _calls_in_expr(e.cond, acc)
                _calls_in_blk(e.then_blk, acc)
                if isinstance(e.else_blk, IfExpr):
                    _calls_in_expr(e.else_blk, acc)
                else:
                    _calls_in_blk(e.else_blk, acc)
            elif isinstance(e, CompExpr):
                _calls_in_expr(e.lo, acc); _calls_in_expr(e.hi, acc); _calls_in_expr(e.body, acc)
            elif isinstance(e, ListExpr):
                for x in e.elems:
                    _calls_in_expr(x, acc)
            elif isinstance(e, (OldExpr, RefExpr)):
                _calls_in_expr(e.expr, acc)

        def _calls_in_blk(b, acc):
            if b is None:
                return
            for st in b.stmts:
                if isinstance(st, LetStmt):
                    _calls_in_expr(st.expr, acc)
                elif isinstance(st, ExprStmt):
                    _calls_in_expr(st.expr, acc)
                elif isinstance(st, ReturnStmt):
                    _calls_in_expr(st.expr, acc)
            _calls_in_expr(b.tail_expr, acc)

        roots = [fn for fn in self.tm.fns.values() if getattr(fn, "extern_c", False)]
        if not roots and self.tm.fns:
            roots = [list(self.tm.fns.values())[-1]]
        seen = set()
        work = set()
        for fn in roots:
            for cl in fn.contracts:
                for it in cl.items:
                    _calls_in_expr(it, work)
        while work:
            nm = work.pop()
            if nm in seen:
                continue
            seen.add(nm)
            sf = self.tm.spec_fns.get(nm)
            if sf is not None:
                for rq in sf.requires:
                    _calls_in_expr(rq, work)
                if sf.decreases is not None:
                    _calls_in_expr(sf.decreases, work)
                _calls_in_blk(sf.body, work)
        return seen

    def _need_rd_helper(self, eb):
        if eb in (2, 4, 8):
            self._rd_helpers.add(eb)
        return {1: None, 2: "__ode2_rd_u16", 4: "__ode2_rd_u32", 8: "__ode2_rd_u64"}[eb]

    def _emit_rd_helpers(self):
        out = []
        if 2 in self._rd_helpers:
            out.append("spec fn __ode2_rd_u16(b: &[u8], o: nat) -> u16 {\n    b[o] + 256 * b[o + 1]\n}")
        if 4 in self._rd_helpers:
            out.append(
                "spec fn __ode2_rd_u32(b: &[u8], o: nat) -> u32 {\n"
                "    b[o] + 256 * b[o + 1] + 65536 * b[o + 2] + 16777216 * b[o + 3]\n}"
            )
        if 8 in self._rd_helpers:
            out.append(
                "spec fn __ode2_rd_u64(b: &[u8], o: nat) -> u64 {\n"
                "    b[o] + 256 * b[o + 1] + 65536 * b[o + 2] + 16777216 * b[o + 3]"
                " + 4294967296 * b[o + 4] + 1099511627776 * b[o + 5]"
                " + 281474976710656 * b[o + 6] + 72057594037927936 * b[o + 7]\n}"
            )
        return out

    def _array_elem_bytes(self, ty):
        if ty is None:
            return 1
        b = ty.base if isinstance(ty, TypeRef) else ty
        if isinstance(b, RefType):
            b = b.inner.base
        if isinstance(b, (ArrayType, SliceType)):
            eb = b.elem.base
            if isinstance(eb, PredType):
                eb = eb.base
            if isinstance(eb, IntType):
                return INT_BYTES[eb.name]
        return 1

    def _fn_is_word_mode(self, fn):
        for p in fn.params:
            b = p.ty.base
            if isinstance(b, PrimType) and b.name in ('u32x4', 'u32x16'):
                return True
            if isinstance(b, RefType) and b.mode == "mut" and isinstance(b.inner.base, ArrayType):
                eb = b.inner.base.elem.base
                if isinstance(eb, IntType) and eb.name == "u32":
                    return True
        for lt in self.tm.fn_local_types.get(fn.name, {}).values():
            if lt and isinstance(lt.base, PrimType) and lt.base.name in ("u32x4", "u32x16"):
                return True
        return False

    # --- Rewrite Ode 2.0 spec expressions so structs project cleanly onto byte-array `.ocl` params ---

    def _rw_spec_type(self, ty):
        """Lower struct types in `.ocl` signatures to flat `[u8; sizeof(S)]` byte arrays."""
        if ty is None:
            return None
        if isinstance(ty, TypeRef):
            return TypeRef(base=self._rw_spec_type(ty.base), trace=ty.trace, align=ty.align, line=ty.line)
        if isinstance(ty, RefType):
            ib = ty.inner.base
            if isinstance(ib, NamedType) and ib.name in self.tm.structs:
                sl = self.tm.structs[ib.name]
                arr = TypeRef(
                    base=ArrayType(elem=TypeRef(base=IntType("u8", line=ty.line), trace=ty.inner.trace, line=ty.line), length=IntLit(sl.total_bytes, ty.line), line=ty.line),
                    trace=ty.inner.trace, align=max(ty.inner.align, sl.align), line=ty.line,
                )
                return RefType(mode=ty.mode, inner=arr, exit_type=None, line=ty.line)
            return RefType(mode=ty.mode, inner=self._rw_spec_type(ty.inner), exit_type=None, line=ty.line)
        if isinstance(ty, ArrayType):
            n = eval_const_int(ty.length, self.tm.consts, self.src)
            ln_e = IntLit(n, ty.line) if n is not None else ty.length
            return ArrayType(elem=self._rw_spec_type(ty.elem), length=ln_e, line=ty.line)
        if isinstance(ty, SliceType):
            return SliceType(elem=self._rw_spec_type(ty.elem), line=ty.line)
        if isinstance(ty, IntType):
            lo_e = ty.lo
            hi_e = ty.hi
            if lo_e is not None:
                v = eval_const_int(lo_e, self.tm.consts, self.src)
                if v is not None: lo_e = IntLit(v, ty.line)
            if hi_e is not None:
                v = eval_const_int(hi_e, self.tm.consts, self.src)
                if v is not None: hi_e = IntLit(v, ty.line)
            return IntType(name=ty.name, lo=lo_e, hi=hi_e, inclusive=ty.inclusive, line=ty.line)
        return ty

    def _rw_spec_expr(self, expr, env_types, slice_len_map=None, fold_consts=False, flat_structs=None):
        """Rewrite struct field projections (`s.l0` -> `s__l0` for flattened local structs, else `__ode2_rd_u64(s, 0)`),
        `.len` (in place facts), and (when `fold_consts=True`) non-shadowed declared integer constants."""
        slice_len_map = slice_len_map or {}
        flat_structs = flat_structs or ()
        if expr is None:
            return None
        if isinstance(expr, IdentExpr):
            if fold_consts and expr.name in self.tm.consts and expr.name not in env_types:
                return IntLit(self.tm.consts[expr.name], expr.line)
            return expr
        if isinstance(expr, OldExpr):
            return OldExpr(expr=self._rw_spec_expr(expr.expr, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), line=expr.line)
        if isinstance(expr, RefExpr):
            return self._rw_spec_expr(expr.expr, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs)
        if isinstance(expr, FieldExpr):
            if expr.field == "len":
                if isinstance(expr.base, IdentExpr) and expr.base.name in slice_len_map:
                    return IdentExpr(name=slice_len_map[expr.base.name], line=expr.line)
                return FieldExpr(base=self._rw_spec_expr(expr.base, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), field="len", line=expr.line)
            base_inner = expr.base.expr if isinstance(expr.base, OldExpr) else expr.base
            if isinstance(base_inner, IdentExpr) and base_inner.name in env_types:
                sn = _base_struct_name(env_types[base_inner.name])
                if sn and sn in self.tm.structs and expr.field in self.tm.structs[sn].field_map:
                    if base_inner.name in flat_structs:
                        return IdentExpr(name=f"{base_inner.name}__{expr.field}", line=expr.line)
                    fl = self.tm.structs[sn].field_map[expr.field]
                    if fl.elem_bytes == 1:
                        return IndexExpr(base=IdentExpr(base_inner.name, expr.line), idx=IntLit(fl.offset, expr.line), line=expr.line)
                    h = self._need_rd_helper(fl.elem_bytes)
                    return CallExpr(callee=IdentExpr(h, expr.line), args=[IdentExpr(base_inner.name, expr.line), IntLit(fl.offset, expr.line)], line=expr.line)
            return FieldExpr(base=self._rw_spec_expr(expr.base, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), field=expr.field, line=expr.line)
        if isinstance(expr, BinExpr):
            return BinExpr(op=expr.op, lhs=self._rw_spec_expr(expr.lhs, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), rhs=self._rw_spec_expr(expr.rhs, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), line=expr.line)
        if isinstance(expr, UnaryExpr):
            return UnaryExpr(op=expr.op, expr=self._rw_spec_expr(expr.expr, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), line=expr.line)
        if isinstance(expr, CallExpr):
            if (
                isinstance(expr.callee, FieldExpr)
                and expr.callee.field in ("u16", "u32", "u64")
                and len(expr.args) == 1
            ):
                eb_m = {"u16": 2, "u32": 4, "u64": 8}[expr.callee.field]
                h = self._need_rd_helper(eb_m)
                bs = self._rw_spec_expr(expr.callee.base, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs)
                ix = self._rw_spec_expr(expr.args[0], env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs)
                return CallExpr(callee=IdentExpr(h, expr.line), args=[bs, ix], line=expr.line)
            rw_callee = self._rw_spec_expr(expr.callee, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs)
            rw_args = [self._rw_spec_expr(a, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs) for a in expr.args]
            # Catch `spec fn` arity mismatches at lowering time (before proof search!).
            sf_key = self._resolve_spec_fn_key(expr.callee, env_types)
            if sf_key is not None:
                sf_decl = self.tm.spec_fns[sf_key]
                if len(rw_args) != len(sf_decl.params):
                    disp_name = format_expr(expr.callee)
                    raise Ode2LowerErr(
                        f"{self.src}: line {expr.line}: `spec fn {disp_name}` expects {len(sf_decl.params)} "
                        f"argument(s), got {len(rw_args)}"
                    )
            return CallExpr(callee=rw_callee, args=rw_args, line=expr.line)
        if isinstance(expr, IndexExpr):
            bs = self._rw_spec_expr(expr.base, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs)
            ix = self._rw_spec_expr(expr.idx, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs)
            if isinstance(expr.base, IdentExpr) and expr.base.name in env_types:
                eb = self._array_elem_bytes(env_types[expr.base.name])
                if eb > 1 and not (isinstance(env_types[expr.base.name].base, RefType) and env_types[expr.base.name].base.mode == "mut" and eb == 4):
                    # Byte-backed strided array indexing inside a spec
                    pass
            return IndexExpr(base=bs, idx=ix, line=expr.line)
        if isinstance(expr, SliceExpr):
            return SliceExpr(base=self._rw_spec_expr(expr.base, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), lo=self._rw_spec_expr(expr.lo, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), hi=self._rw_spec_expr(expr.hi, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), line=expr.line)
        if isinstance(expr, IfExpr):
            eb = self._rw_spec_expr(expr.else_blk, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs) if isinstance(expr.else_blk, IfExpr) else self._rw_spec_block(expr.else_blk, env_types, slice_len_map)
            return IfExpr(cond=self._rw_spec_expr(expr.cond, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), then_blk=self._rw_spec_block(expr.then_blk, env_types, slice_len_map), else_blk=eb, line=expr.line)
        if isinstance(expr, CompExpr):
            sub = dict(env_types); sub[expr.var] = TypeRef(base=IntType("u64", line=expr.line), line=expr.line)
            return CompExpr(body=self._rw_spec_expr(expr.body, sub, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), var=expr.var, lo=self._rw_spec_expr(expr.lo, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), hi=self._rw_spec_expr(expr.hi, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs), line=expr.line)
        if isinstance(expr, ListExpr):
            return ListExpr(elems=[self._rw_spec_expr(x, env_types, slice_len_map, fold_consts=fold_consts, flat_structs=flat_structs) for x in expr.elems], line=expr.line)
        return expr

    def _rw_spec_block(self, blk, env_types, slice_len_map=None):
        stmts = []
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                stmts.append(LetStmt(name=st.name, ty=self._rw_spec_type(st.ty), expr=self._rw_spec_expr(st.expr, env_types, slice_len_map), line=st.line))
            elif isinstance(st, ExprStmt):
                stmts.append(ExprStmt(expr=self._rw_spec_expr(st.expr, env_types, slice_len_map), line=st.line))
            else:
                raise Ode2LowerErr(f"{self.src}: line {st.line}: unsupported statement `{type(st).__name__}` inside `spec fn` body")
        return Block(stmts=stmts, tail_expr=self._rw_spec_expr(blk.tail_expr, env_types, slice_len_map), line=blk.line)

    def _spec_le_bytes_width(self, expr, _seen=None):
        """If `expr` is `le_bytes(eb, [...])` or calls a (possibly forwarding) `spec fn` whose
        body returns `le_bytes(eb, [...])` with `eb in {2, 4, 8}`, return `eb`; else 1."""
        if not isinstance(expr, CallExpr):
            return 1
        if (
            isinstance(expr.callee, IdentExpr)
            and expr.callee.name == "le_bytes"
            and len(expr.args) == 2
            and isinstance(expr.args[0], IntLit)
            and expr.args[0].value in (2, 4, 8)
        ):
            return expr.args[0].value
        fname = self._resolve_spec_fn_key(expr.callee)
        seen = set() if _seen is None else _seen
        if not fname or fname in seen or len(seen) >= 8:
            return 1
        seen.add(fname)
        sf = self.tm.spec_fns[fname]
        body_e = sf.body.tail_expr
        if body_e is None and len(sf.body.stmts) == 1 and isinstance(sf.body.stmts[0], ReturnStmt):
            body_e = sf.body.stmts[0].expr
        return self._spec_le_bytes_width(body_e, seen)

    def _exact_div_const(self, expr, d):
        """Return an AST expression equal to `expr / d` when `expr` is syntactically divisible by `d`,
        or `None` otherwise (avoiding opaque quotient variables in `wrote` range deltas)."""
        if d == 1:
            return expr
        if isinstance(expr, IntLit):
            if expr.value % d == 0:
                return IntLit(expr.value // d, expr.line)
            return None
        if isinstance(expr, BinExpr):
            if expr.op == "*":
                if isinstance(expr.rhs, IntLit) and expr.rhs.value > 0:
                    g = math.gcd(expr.rhs.value, d)
                    if g > 1:
                        sub = self._exact_div_const(expr.lhs, d // g)
                        if sub is not None:
                            q = expr.rhs.value // g
                            return sub if q == 1 else BinExpr("*", sub, IntLit(q, expr.rhs.line), expr.line)
                if isinstance(expr.lhs, IntLit) and expr.lhs.value > 0:
                    g = math.gcd(expr.lhs.value, d)
                    if g > 1:
                        sub = self._exact_div_const(expr.rhs, d // g)
                        if sub is not None:
                            q = expr.lhs.value // g
                            return sub if q == 1 else BinExpr("*", IntLit(q, expr.lhs.line), sub, expr.line)
                ql = self._exact_div_const(expr.lhs, d)
                if ql is not None:
                    return BinExpr("*", ql, expr.rhs, expr.line)
                qr = self._exact_div_const(expr.rhs, d)
                if qr is not None:
                    return BinExpr("*", expr.lhs, qr, expr.line)
                return None
            if expr.op in ("+", "-"):
                ql = self._exact_div_const(expr.lhs, d)
                qr = self._exact_div_const(expr.rhs, d)
                if ql is not None and qr is not None:
                    return BinExpr(expr.op, ql, qr, expr.line)
        return None

    def _free_vars(self, expr, bound):
        out = []
        def walk(e, b):
            if e is None: return
            if isinstance(e, IdentExpr):
                if e.name not in b and e.name not in self.tm.consts and e.name not in self.tm.spec_fns and e.name not in self.tm.use_aliases and e.name not in out:
                    out.append(e.name)
            elif isinstance(e, BinExpr): walk(e.lhs, b); walk(e.rhs, b)
            elif isinstance(e, UnaryExpr): walk(e.expr, b)
            elif isinstance(e, CallExpr):
                walk(e.callee, b)
                for a in e.args: walk(a, b)
            elif isinstance(e, IndexExpr): walk(e.base, b); walk(e.idx, b)
            elif isinstance(e, SliceExpr): walk(e.base, b); walk(e.lo, b); walk(e.hi, b)
            elif isinstance(e, FieldExpr): walk(e.base, b)
            elif isinstance(e, IfExpr):
                walk(e.cond, b)
                for st in e.then_blk.stmts:
                    if isinstance(st, LetStmt): walk(st.expr, b); b = b | {st.name}
                walk(e.then_blk.tail_expr, b)
                if isinstance(e.else_blk, IfExpr): walk(e.else_blk, b)
                else:
                    for st in e.else_blk.stmts:
                        if isinstance(st, LetStmt): walk(st.expr, b); b = b | {st.name}
                    walk(e.else_blk.tail_expr, b)
            elif isinstance(e, CompExpr): walk(e.lo, b); walk(e.hi, b); walk(e.body, b | {e.var})
            elif isinstance(e, ListExpr):
                for x in e.elems: walk(x, b)
            elif isinstance(e, (OldExpr, RefExpr)): walk(e.expr, b)
        walk(expr, set(bound))
        return out

    def _subst_spec_var(self, expr, name, repl):
        """Capture-avoiding substitution of pure Layer-0 `let` binding `name -> repl` inside a `spec fn` expression."""
        if expr is None:
            return None
        if isinstance(expr, IdentExpr):
            return repl if expr.name == name else expr
        if isinstance(expr, BinExpr):
            return BinExpr(expr.op, self._subst_spec_var(expr.lhs, name, repl), self._subst_spec_var(expr.rhs, name, repl), expr.line)
        if isinstance(expr, UnaryExpr):
            return UnaryExpr(expr.op, self._subst_spec_var(expr.expr, name, repl), expr.line)
        if isinstance(expr, CallExpr):
            return CallExpr(expr.callee, [self._subst_spec_var(a, name, repl) for a in expr.args], expr.line)
        if isinstance(expr, IndexExpr):
            return IndexExpr(self._subst_spec_var(expr.base, name, repl), self._subst_spec_var(expr.idx, name, repl), expr.line)
        if isinstance(expr, SliceExpr):
            return SliceExpr(self._subst_spec_var(expr.base, name, repl), self._subst_spec_var(expr.lo, name, repl), self._subst_spec_var(expr.hi, name, repl), expr.line)
        if isinstance(expr, FieldExpr):
            return FieldExpr(self._subst_spec_var(expr.base, name, repl), expr.field, expr.line)
        if isinstance(expr, CompExpr):
            lo2 = self._subst_spec_var(expr.lo, name, repl)
            hi2 = self._subst_spec_var(expr.hi, name, repl)
            b2 = expr.body if expr.var == name else self._subst_spec_var(expr.body, name, repl)
            return CompExpr(b2, expr.var, lo2, hi2, expr.line)
        if isinstance(expr, ListExpr):
            return ListExpr([self._subst_spec_var(x, name, repl) for x in expr.elems], expr.line)
        if isinstance(expr, IfExpr):
            c2 = self._subst_spec_var(expr.cond, name, repl)
            tb2 = self._subst_spec_blk(expr.then_blk, name, repl)
            eb2 = self._subst_spec_var(expr.else_blk, name, repl) if isinstance(expr.else_blk, IfExpr) else self._subst_spec_blk(expr.else_blk, name, repl)
            return IfExpr(c2, tb2, eb2, expr.line)
        return expr

    def _subst_spec_blk(self, blk, name, repl):
        out_st = []
        shadowed = False
        for st in blk.stmts:
            if shadowed:
                out_st.append(st)
                continue
            if isinstance(st, LetStmt):
                out_st.append(LetStmt(st.name, st.ty, self._subst_spec_var(st.expr, name, repl), st.storage, st.line))
                if st.name == name:
                    shadowed = True
            elif isinstance(st, ExprStmt):
                out_st.append(ExprStmt(self._subst_spec_var(st.expr, name, repl), st.line))
            else:
                out_st.append(st)
        tail = blk.tail_expr if shadowed else self._subst_spec_var(blk.tail_expr, name, repl)
        return Block(out_st, tail, blk.line)

    def _inline_scalar_spec_lets(self, blk):
        """Inline pure Layer-0 `let` bindings inside scalar/byte `spec fn` blocks (`Core.lean:seval` does not eval `.letx`)."""
        expr = blk.tail_expr
        for st in reversed(blk.stmts):
            if isinstance(st, LetStmt):
                expr = self._subst_spec_var(expr, st.name, st.expr)
        if isinstance(expr, IfExpr):
            tb = self._inline_scalar_spec_lets(expr.then_blk)
            eb = self._inline_scalar_spec_lets(Block([], expr.else_blk, expr.else_blk.line)).tail_expr if isinstance(expr.else_blk, IfExpr) else self._inline_scalar_spec_lets(expr.else_blk)
            expr = IfExpr(expr.cond, tb, eb, expr.line)
        return Block([], expr, blk.line)

    def _format_spec_fn(self, sf):
        env_types = {p.name: p.ty for p in sf.params}
        ps = ", ".join(f"{p.name}: {format_type(self._rw_spec_type(p.ty))}" for p in sf.params)
        rt = format_type(self._rw_spec_type(sf.ret_ty))
        lines = [f"spec fn {sf.name}({ps}) -> {rt}"]
        for rq in sf.requires:
            lines.append(f"    requires {format_expr(self._rw_spec_expr(rq, env_types))}")
        if sf.decreases is not None:
            lines.append(f"    decreases {format_expr(self._rw_spec_expr(sf.decreases, env_types))}")
        blk = self._rw_spec_block(sf.body, env_types)
        is_word_ret = isinstance(sf.ret_ty.base, ArrayType) and self._array_elem_bytes(sf.ret_ty) == 4
        if not is_word_ret and any(isinstance(st, LetStmt) for st in blk.stmts):
            blk = self._inline_scalar_spec_lets(blk)
        # If a `[u8; N]` comprehension `spec fn` calls a helper with non-bare args (e.g. `src.len`),
        # or is a private helper `spec fn` whose element body is not a bare `h(ident/int...)` call
        # (e.g. `[if i % 8 == 0 { ... } else ... for i in 0..104]`), lift the element expression into
        # `__ode2_elem_<sf>(params..., var)` so `Core.lean:frameRunOf` recognizes it as a `FrameRun`
        # and preserves local-buffer `q.frq` trace authorization across `join invariant` (M2 = 0).
        if (
            not blk.stmts
            and isinstance(blk.tail_expr, CompExpr)
            and isinstance(sf.ret_ty.base, ArrayType)
            and self._array_elem_bytes(sf.ret_ty) == 1
        ):
            comp = blk.tail_expr
            is_bare_call = (
                isinstance(comp.body, CallExpr)
                and isinstance(comp.body.callee, IdentExpr)
                and comp.body.callee.name not in ("len", "le_bytes", "bytes_of", "word", "words")
                and all(isinstance(a, (IdentExpr, IntLit)) for a in comp.body.args)
            )
            # Never split a recursive `spec fn` across `__ode2_elem_<sf>` (would turn direct recursion
            # into mutual recursion and detach `decreases`).
            is_recursive = sf.decreases is not None or (f"{sf.name}(" in format_expr(comp.body))
            needs_wrap = (
                not is_recursive
                and (
                    (isinstance(comp.body, CallExpr) and any(not isinstance(a, (IdentExpr, IntLit)) for a in comp.body.args))
                    or (not is_bare_call and "__" not in sf.name and sf.name not in self._exported_spec_fns)
                )
            )
            if needs_wrap:
                ename = f"__ode2_elem_{sf.name}"
                pnames = [p.name for p in sf.params]
                eparams = f"{ps}, {comp.var}: nat" if ps else f"{comp.var}: nat"
                eargs = f"{', '.join(pnames)}, {comp.var}" if pnames else comp.var
                self.extra_spec_fns.append(
                    f"spec fn {ename}({eparams}) -> nat {{\n    {format_expr(comp.body)}\n}}"
                )
                lo_s = format_expr(comp.lo)
                hi_s = format_expr(comp.hi)
                lines.append("{")
                lines.append(f"    [{ename}({eargs}) for {comp.var} in {lo_s}..{hi_s}]")
                lines.append("}")
                return "\n".join(lines)
        lines.append("{")
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                ts = f": {format_type(st.ty)}" if st.ty is not None else ""
                lines.append(f"    let {st.name}{ts} = {format_expr(st.expr)}")
            elif isinstance(st, ExprStmt):
                lines.append(f"    {format_expr(st.expr)}")
        if blk.tail_expr is not None:
            lines.append(f"    {format_expr(blk.tail_expr)}")
        lines.append("}")
        return "\n".join(lines)


    # --- Direct `hl_ast` Expression & Statement IR Builder (ZERO pre-2.0 text!) ---

    def _is_frame_on(self, storage, arch):
        if storage is None:
            return False
        return storage.target is None or storage.target == arch

    def _hl_type_str(self, ty):
        if ty is None:
            return "u64"
        b = ty.base if isinstance(ty, TypeRef) else ty
        if isinstance(b, PredType):
            b = b.base
        if isinstance(b, PrimType) and b.name in ("u32x4", "u32x16"):
            return b.name
        return "u64"

    def _collect_addr_taken(self, blk):
        taken = set()
        bindings = {}
        def take(name):
            if name in bindings:
                taken.add(bindings[name])
        def walk_e(e):
            if e is None: return
            if isinstance(e, RefExpr):
                r = e.expr
                while isinstance(r, (FieldExpr, IndexExpr, SliceExpr)): r = r.base
                if isinstance(r, IdentExpr): take(r.name)
                walk_e(e.expr)
            elif isinstance(e, CallExpr):
                walk_e(e.callee)
                fn_decl = self.tm.fns.get(e.callee.name) if isinstance(e.callee, IdentExpr) else None
                for idx, a in enumerate(e.args):
                    if (
                        fn_decl is not None
                        and idx < len(fn_decl.params)
                        and isinstance(fn_decl.params[idx].ty.base, RefType)
                        and isinstance(a, IdentExpr)
                    ):
                        take(a.name)
                    walk_e(a)
            elif isinstance(e, BinExpr): walk_e(e.lhs); walk_e(e.rhs)
            elif isinstance(e, UnaryExpr): walk_e(e.expr)
            elif isinstance(e, IndexExpr): walk_e(e.base); walk_e(e.idx)
            elif isinstance(e, SliceExpr): walk_e(e.base); walk_e(e.lo); walk_e(e.hi)
            elif isinstance(e, FieldExpr): walk_e(e.base)
            elif isinstance(e, ListExpr):
                for x in e.elems: walk_e(x)
            elif isinstance(e, IfExpr):
                walk_e(e.cond); walk_b(e.then_blk)
                if isinstance(e.else_blk, IfExpr): walk_e(e.else_blk)
                elif isinstance(e.else_blk, Block): walk_b(e.else_blk)
        def walk_b(b, index=None):
            outer = bindings.copy()
            if index is not None:
                bindings.pop(index, None)
            for st in b.stmts:
                if isinstance(st, (LetStmt, VarStmt)):
                    walk_e(st.expr if isinstance(st, LetStmt) else st.init)
                    bindings[st.name] = id(st)
                elif isinstance(st, AssignStmt): walk_e(st.target); walk_e(st.expr)
                elif isinstance(st, ExprStmt): walk_e(st.expr)
                elif isinstance(st, ReturnStmt): walk_e(st.expr)
                elif isinstance(st, IfStmt):
                    walk_e(st.cond); walk_b(st.then_blk)
                    if isinstance(st.else_blk, IfStmt): walk_b(Block([st.else_blk]))
                    elif isinstance(st.else_blk, Block): walk_b(st.else_blk)
                elif isinstance(st, (ForStmt, UnrollStmt)):
                    walk_e(st.lo); walk_e(st.hi); walk_b(st.body, st.var)
                elif isinstance(st, WhileStmt): walk_e(st.cond); walk_b(st.body)
                elif isinstance(st, TargetBlockStmt): walk_b(st.body)
                elif isinstance(st, Block): walk_b(st)
            bindings.clear()
            bindings.update(outer)
        walk_b(blk)
        return taken

    def _ir_off_load(self, buf_nm, off_e, eb, ln):
        if eb == 1: return H.IndexLoad(buf_nm, off_e, "u8", ln)
        if eb == 2:
            b0 = H.IndexLoad(buf_nm, off_e, "u8", ln)
            b1 = H.IndexLoad(buf_nm, H.BinOp("+", off_e, H.Num(1, ln), ln), "u8", ln)
            return H.BinOp("+", b0, H.BinOp("<<", b1, H.Num(8, ln), ln), ln)
        if eb == 4: return H.IndexLoad(buf_nm, off_e, "u32", ln)
        if eb == 8: return H.IndexLoad(buf_nm, off_e, "u64", ln)
        raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported scalar load width {eb}")

    def _ir_strided_load(self, buf_nm, idx_e, eb, ln):
        if eb == 1: return H.IndexLoad(buf_nm, idx_e, "u8", ln)
        if eb == 2:
            sh = H.BinOp("<<", idx_e, H.Num(1, ln), ln)
            b0 = H.IndexLoad(buf_nm, sh, "u8", ln)
            b1 = H.IndexLoad(buf_nm, H.BinOp("+", sh, H.Num(1, ln), ln), "u8", ln)
            return H.BinOp("+", b0, H.BinOp("<<", b1, H.Num(8, ln), ln), ln)
        if eb == 4: return H.IndexLoad(buf_nm, H.BinOp("<<", idx_e, H.Num(2, ln), ln), "u32", ln)
        if eb == 8: return H.IndexLoad(buf_nm, H.BinOp("<<", idx_e, H.Num(3, ln), ln), "u64", ln)
        raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported strided load width {eb}")

    def _ir_off_store(self, buf_nm, off_e, val_e, eb, ln, out):
        if eb == 1:
            out.append(H.StoreStmt(buf_nm, off_e, "u8", val_e, ln))
        elif eb == 2:
            # Evaluate val_e once into a block-scoped temp so `a[i] := a[i] + 1` never re-reads the low byte.
            self._comp_seq += 1
            tv = f"__u16v_{self._comp_seq}"
            blk_stmts = [H.LetStmt(tv, "u64", val_e, False, ln)]
            vref = H.Var(tv, ln)
            if isinstance(off_e, (H.Num, H.Var)):
                oref = off_e
            else:
                to = f"__u16o_{self._comp_seq}"
                blk_stmts.append(H.LetStmt(to, "u64", off_e, False, ln))
                oref = H.Var(to, ln)
            blk_stmts.append(H.StoreStmt(buf_nm, oref, "u8", H.BinOp("&", vref, H.Num(255, ln), ln), ln))
            blk_stmts.append(H.StoreStmt(buf_nm, H.BinOp("+", oref, H.Num(1, ln), ln), "u8", H.BinOp("&", H.BinOp(">>", vref, H.Num(8, ln), ln), H.Num(255, ln), ln), ln))
            out.append(H.BlockStmt(blk_stmts, ln))
        elif eb == 4:
            out.append(H.StoreStmt(buf_nm, off_e, "u32", val_e, ln))
        elif eb == 8:
            out.append(H.StoreStmt(buf_nm, off_e, "u64", val_e, ln))
        else:
            raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported scalar store width {eb}")

    def _ir_strided_store(self, buf_nm, idx_e, val_e, eb, ln, out):
        if eb == 1:
            out.append(H.StoreStmt(buf_nm, idx_e, "u8", val_e, ln))
        elif eb == 2:
            self._ir_off_store(buf_nm, H.BinOp("<<", idx_e, H.Num(1, ln), ln), val_e, 2, ln, out)
        elif eb == 4:
            out.append(H.StoreStmt(buf_nm, H.BinOp("<<", idx_e, H.Num(2, ln), ln), "u32", val_e, ln))
        elif eb == 8:
            out.append(H.StoreStmt(buf_nm, H.BinOp("<<", idx_e, H.Num(3, ln), ln), "u64", val_e, ln))
        else:
            raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported strided store width {eb}")

    def _lower_cond_ir(self, expr, ctx):
        ln = getattr(expr, "line", 1)
        if isinstance(expr, UnaryExpr) and expr.op == "!":
            return H.NotOp(self._lower_cond_ir(expr.expr, ctx), ln)
        if isinstance(expr, BinExpr):
            if expr.op in ("&&", "||"):
                return H.BoolOp(expr.op, self._lower_cond_ir(expr.lhs, ctx), self._lower_cond_ir(expr.rhs, ctx), ln)
            if expr.op in ("==", "!=", "<", "<=", ">", ">="):
                return H.Cmp(expr.op, self._lower_expr_ir(expr.lhs, ctx), self._lower_expr_ir(expr.rhs, ctx), ln)
        return H.Cmp("!=", self._lower_expr_ir(expr, ctx), H.Num(0, ln), ln)

    def _lower_expr_ir(self, expr, ctx):
        ln = getattr(expr, "line", 1)
        if expr is None:
            return H.Num(0, ln)
        if isinstance(expr, IntLit):
            return H.Num(expr.value, ln)
        if isinstance(expr, BoolLit):
            return H.Num(1 if expr.value else 0, ln)
        if isinstance(expr, IdentExpr):
            if expr.name in self.tm.consts:
                return H.Num(self.tm.consts[expr.name], ln)
            return H.Var(expr.name, ln)
        if isinstance(expr, RefExpr):
            return self._lower_expr_ir(expr.expr, ctx)
        if isinstance(expr, UnaryExpr):
            sub = self._lower_expr_ir(expr.expr, ctx)
            if expr.op == "!": return H.NotOp(self._lower_cond_ir(expr.expr, ctx), ln)
            if expr.op == "~":
                from ode2_type import _infer_expr_type
                ity = _infer_expr_type(expr.expr, ctx["env_types"], self.tm)
                wb = 64
                if ity is not None:
                    ib = ity.base.base if isinstance(ity.base, PredType) else ity.base
                    if isinstance(ib, IntType):
                        wb = INT_BITS[ib.name]
                return H.BinOp("^", sub, H.Num((1 << wb) - 1, ln), ln)
            if expr.op == "-": return H.BinOp("-", H.Num(0, ln), sub, ln)
            raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported unary op `{expr.op}`")
        if isinstance(expr, BinExpr):
            if expr.op in ("==", "!=", "<", "<=", ">", ">="):
                return H.Cmp(expr.op, self._lower_expr_ir(expr.lhs, ctx), self._lower_expr_ir(expr.rhs, ctx), ln)
            if expr.op in ("&&", "||"):
                return H.BoolOp(expr.op, self._lower_cond_ir(expr.lhs, ctx), self._lower_cond_ir(expr.rhs, ctx), ln)
            cv = eval_const_int(expr, self.tm.consts, self.src)
            if cv is not None and 0 <= cv < (1 << 64):
                return H.Num(cv, ln)
            return H.BinOp(expr.op, self._lower_expr_ir(expr.lhs, ctx), self._lower_expr_ir(expr.rhs, ctx), ln)
        if isinstance(expr, FieldExpr):
            if expr.field == "len":
                if isinstance(expr.base, IdentExpr) and expr.base.name in ctx["slice_len_map"]:
                    return H.Var(ctx["slice_len_map"][expr.base.name], ln)
                if isinstance(expr.base, IdentExpr) and expr.base.name in ctx["env_types"]:
                    bt = ctx["env_types"][expr.base.name]
                    ib = bt.base.inner.base if isinstance(bt.base, RefType) else bt.base
                    if isinstance(ib, ArrayType):
                        n = eval_const_int(ib.length, self.tm.consts, self.src)
                        if n is not None:
                            return H.Num(n, ln)
            if isinstance(expr.base, IndexExpr) and isinstance(expr.base.base, IdentExpr):
                anm = expr.base.base.name
                if anm in ctx["soa_arrays"]:
                    sl, _ = ctx["soa_arrays"][anm]
                    fl = sl.field_map[expr.field]
                    idx_ir = self._lower_expr_ir(expr.base.idx, ctx)
                    return self._ir_strided_load(f"{anm}__{fl.name}", idx_ir, fl.elem_bytes, ln)
            if isinstance(expr.base, IdentExpr) and expr.base.name in ctx["flat_structs"]:
                return H.Var(f"{expr.base.name}__{expr.field}", ln)
            if isinstance(expr.base, IdentExpr) and expr.base.name in ctx["env_types"]:
                sn = _base_struct_name(ctx["env_types"][expr.base.name])
                if sn and sn in self.tm.structs and expr.field in self.tm.structs[sn].field_map:
                    fl = self.tm.structs[sn].field_map[expr.field]
                    return self._ir_off_load(expr.base.name, H.Num(fl.offset, ln), fl.elem_bytes, ln)
            raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported field access `{format_expr(expr)}`")
        if isinstance(expr, IndexExpr):
            if not isinstance(expr.base, IdentExpr):
                raise Ode2LowerErr(f"{self.src}: line {ln}: indexing requires a named buffer or array")
            bnm = expr.base.name
            ix_ir = self._lower_expr_ir(expr.idx, ctx)
            eb = self._array_elem_bytes(ctx["env_types"].get(bnm))
            return self._ir_strided_load(bnm, ix_ir, eb, ln)
        if isinstance(expr, CallExpr):
            if isinstance(expr.callee, FieldExpr) and isinstance(expr.callee.base, IdentExpr):
                bnm = expr.callee.base.name
                fld = expr.callee.field
                if fld == "u8" and len(expr.args) == 1:
                    raise Ode2LowerErr(
                        f"{self.src}: line {ln}: use byte indexing `{bnm}[{format_expr(expr.args[0])}]` instead of `{bnm}.u8(...)`"
                    )
                if fld == "u16" and len(expr.args) == 1:
                    idx_s = format_expr(expr.args[0])
                    raise Ode2LowerErr(
                        f"{self.src}: line {ln}: runtime `{bnm}.u16({idx_s})` is not a 1-instruction load in Ode "
                        f"(use `load_u16_le({bnm}, {idx_s})` from `std/bytes.ode`, or explicit "
                        f"`{bnm}[{idx_s}] + {bnm}[{idx_s} + 1] * 256`)"
                    )
                if fld in ("u32", "u64", "u32x4", "u32x16") and len(expr.args) == 1:
                    return H.IndexLoad(bnm, self._lower_expr_ir(expr.args[0], ctx), fld, ln)
                if bnm in self.tm.use_aliases:
                    return H.Call(f"{bnm}.{fld}", self._lower_call_args(expr.args, ctx, f"{bnm}.{fld}"), ln)
            if isinstance(expr.callee, IdentExpr):
                nm = expr.callee.name
                if nm == "u8" and len(expr.args) == 1:
                    return H.BinOp("&", self._lower_expr_ir(expr.args[0], ctx), H.Num(0xFF, ln), ln)
                if nm == "u16" and len(expr.args) == 1:
                    return H.BinOp("&", self._lower_expr_ir(expr.args[0], ctx), H.Num(0xFFFF, ln), ln)
                if nm == "u32" and len(expr.args) == 1:
                    return H.BinOp("&", self._lower_expr_ir(expr.args[0], ctx), H.Num(0xFFFFFFFF, ln), ln)
                if nm == "u64" and len(expr.args) == 1:
                    return self._lower_expr_ir(expr.args[0], ctx)
                if nm == "select" and len(expr.args) == 3:
                    return H.Select(
                        self._lower_cond_ir(expr.args[0], ctx),
                        self._lower_expr_ir(expr.args[1], ctx),
                        self._lower_expr_ir(expr.args[2], ctx),
                        ln,
                    )
                return H.Call(nm, self._lower_call_args(expr.args, ctx, nm), ln)
            raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported call target `{format_expr(expr.callee)}`")
        if isinstance(expr, StructLitExpr):
            raise Ode2LowerErr(
                f"{self.src}: line {ln}: struct literal `{expr.name} {{ ... }}` is not supported as a runtime value; "
                f"declare `var s: {expr.name}` and assign fields `s.field := ...` explicitly"
            )
        if isinstance(expr, IfExpr):
            raise Ode2LowerErr(
                f"{self.src}: line {ln}: conditional `if ... {{ ... }} else {{ ... }}` cannot be used as a runtime value expression; "
                f"use a statement `if`/`else` (when the condition is `trace`-authorized) or branchless `select(cond, a, b)` (when both arms are safe to evaluate)"
            )
        raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported runtime expression `{type(expr).__name__}`")

    def _lower_call_args(self, args, ctx, callee_name=None):
        callee_fn = self.tm.fns.get(callee_name) if callee_name else None
        out = []
        for idx, a in enumerate(args):
            inner = a.expr if isinstance(a, RefExpr) else a
            if isinstance(inner, IdentExpr) and inner.name in ctx["slice_len_map"]:
                out.append(H.Var(inner.name, a.line))
                out.append(H.Var(ctx["slice_len_map"][inner.name], a.line))
            elif isinstance(inner, IdentExpr) and inner.name in ctx["soa_arrays"]:
                sl, _ = ctx["soa_arrays"][inner.name]
                for fl in sl.fields:
                    out.append(H.Var(f"{inner.name}__{fl.name}", a.line))
            elif (
                callee_fn is not None
                and idx < len(callee_fn.params)
                and isinstance(callee_fn.params[idx].ty.base, RefType)
                and isinstance(callee_fn.params[idx].ty.base.inner.base, SliceType)
                and isinstance(inner, IdentExpr)
                and inner.name in ctx["env_types"]
            ):
                # Passing a fixed-size `&[u8; N]` array to a `&[u8]` slice parameter supplies `(ptr, N)`.
                aty = ctx["env_types"][inner.name].base
                if isinstance(aty, RefType):
                    aty = aty.inner.base
                if isinstance(aty, ArrayType):
                    n_el = eval_const_int(aty.length, self.tm.consts, self.src)
                    if n_el is not None and n_el > 0:
                        out.append(H.Var(inner.name, a.line))
                        out.append(H.Num(n_el, a.line))
                        continue
                out.append(self._lower_expr_ir(a, ctx))
            else:
                out.append(self._lower_expr_ir(a, ctx))
        return out

    def _norm_comp_body(self, comp, env_types):
        """Compare bodies modulo the binder. '#' cannot occur in a source name."""
        slot = IdentExpr("#index", comp.line)
        body = self._subst_spec_var(comp.body, comp.var, slot)
        return format_expr(self._rw_spec_expr(body, env_types))

    def _array_const_len(self, ty):
        if ty is None:
            return None
        b = ty.base
        if isinstance(b, RefType):
            b = b.inner.base
        if isinstance(b, ArrayType):
            return eval_const_int(b.length, self.tm.consts, self.src)
        return None

    def _sequence_spec(self, fn_name, lnm, comp_e, n_el, env_types, free_vs, packed=None, prefix=False):
        """Name a comprehension over the full output, even for a prefix proof."""
        self._comp_seq += 1
        ename = f"__ode2_elem_{fn_name}_{lnm}_{self._comp_seq}"
        kind = "inv" if prefix and not packed else "seq"
        dname = f"__ode2_{kind}_{fn_name}_{lnm}_{self._comp_seq}"
        fparams = ", ".join(f"{v}: {format_type(self._rw_spec_type(env_types[v]))}" for v in free_vs)
        eb_v = packed or self._array_elem_bytes(env_types[lnm])
        elem_ty_nm = {1: "u8", 2: "u16", 4: "u32", 8: "u64"}[eb_v]
        if packed is None:
            full = CompExpr(comp_e.body, comp_e.var, comp_e.lo, IntLit(n_el, comp_e.line), comp_e.line) if prefix else comp_e
            comp_rw = format_expr(self._rw_spec_expr(full, env_types))
            self.extra_spec_fns.append(f"spec fn {dname}({fparams}) -> [{elem_ty_nm}; {n_el}] {{\n    {comp_rw}\n}}")
            return dname, ", ".join(free_vs)
        eparams = f"{fparams}, {comp_e.var}: nat" if fparams else f"{comp_e.var}: nat"
        index = comp_e.var if "__i" in free_vs else "__i"
        eargs = ", ".join([*free_vs, index])
        ebody = format_expr(self._rw_spec_expr(comp_e.body, env_types))
        self.extra_spec_fns.append(
            f"spec fn {ename}({eparams}) -> {elem_ty_nm} {{\n    {ebody}\n}}"
        )
        self.extra_spec_fns.append(
            f"spec fn {dname}({fparams}) -> [u8; {n_el * eb_v}] {{\n    le_bytes({eb_v}, [{ename}({eargs}) for {index} in 0..{n_el}])\n}}"
        )
        cargs = ", ".join(free_vs)
        return dname, cargs

    def _prefix_elements(self, inv, invs, ctx, spec_eb, expected=None):
        """Convert a byte-prefix length to a count of whole elements."""
        sl_e = inv.lhs
        buf_nm = sl_e.base.name
        env_types, sl_map = ctx["env_types"], ctx["slice_len_map"]
        hi_rw = self._rw_spec_expr(sl_e.hi, env_types, sl_map)
        hi_s = format_expr(hi_rw)
        out_eb = self._array_elem_bytes(env_types[buf_nm])
        if out_eb != 1 or spec_eb == 1:
            return hi_s
        q = self._exact_div_const(hi_rw, spec_eb)
        if q is not None:
            return format_expr(q)
        # Use the equality for the count the cOder wrote, irrespective of
        # the order of the other clauses. No general algebraic search.
        if isinstance(hi_rw, IdentExpr):
            for eq in invs:
                if not isinstance(eq, BinExpr) or eq.op != "==":
                    continue
                for name, value in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs)):
                    if not isinstance(name, IdentExpr) or name.name != hi_rw.name:
                        continue
                    q = self._exact_div_const(self._rw_spec_expr(value, env_types, sl_map), spec_eb)
                    if q is not None and (expected is None or format_expr(q) == expected):
                        return format_expr(q)
        example = expected or "k"
        raise Ode2LowerErr(
            f"{self.src}: line {inv.line}: output-prefix invariant `{format_expr(inv)}` "
            f"uses byte bound `{hi_s}` for a {spec_eb}-byte `le_bytes({spec_eb}, ...)` specification; "
            f"write the bound as an explicit multiple of {spec_eb} (e.g. `{buf_nm}[0..({example} * {spec_eb})] == ...` "
            f"or include `{hi_s} == {example} * {spec_eb}` in `invariant`)"
        )

    def _lower_loop_clauses_ir(self, invs, ctx):
        maintains = []
        writes = []
        fn_name = ctx["fn_name"]
        env_types = ctx["env_types"]
        param_types = ctx.get("param_types", env_types)
        sl_map = ctx["slice_len_map"]
        for inv in invs:
            if isinstance(inv, BinExpr) and inv.op == "==" and isinstance(inv.lhs, SliceExpr):
                sl_e = inv.lhs
                if isinstance(sl_e.base, IdentExpr):
                    lo_is_zero = sl_e.lo is None or (isinstance(sl_e.lo, IntLit) and sl_e.lo.value == 0)
                    if not lo_is_zero or sl_e.hi is None:
                        raise Ode2LowerErr(
                            f"{self.src}: line {inv.line}: loop prefix invariant `{format_expr(inv)}` must start at `0` (`out[0..i] == ...`)"
                        )
                    buf_nm = sl_e.base.name
                    param = param_types.get(buf_nm)
                    if param is None or not isinstance(param.base, RefType) or param.base.mode not in ("out", "mut"):
                        raise Ode2LowerErr(
                            f"{self.src}: line {inv.line}: a prefix invariant describes an output parameter; "
                            f"`{buf_nm}` is not an output of `{fn_name}`"
                        )
                    if writes:
                        raise Ode2LowerErr(f"{self.src}: line {inv.line}: a loop or join can state one output range")
                    hi_s = format_expr(self._rw_spec_expr(sl_e.hi, env_types, sl_map))
                    if isinstance(inv.rhs, SliceExpr):
                        rlo_zero = inv.rhs.lo is None or (isinstance(inv.rhs.lo, IntLit) and inv.rhs.lo.value == 0)
                        if not rlo_zero:
                            raise Ode2LowerErr(
                                f"{self.src}: line {inv.line}: right-hand slice in `{format_expr(inv)}` must start at `0` (`rhs[0..i]`)"
                            )
                        if inv.rhs.hi is None:
                            raise Ode2LowerErr(
                                f"{self.src}: line {inv.line}: right-hand slice needs the same explicit upper bound as the output "
                                f"(write `rhs[0..{hi_s}]`)"
                            )
                        rhi_s = format_expr(self._rw_spec_expr(inv.rhs.hi, env_types, sl_map))
                        if rhi_s != hi_s:
                            raise Ode2LowerErr(
                                f"{self.src}: line {inv.line}: right-hand slice upper bound `{rhi_s}` must match left slice bound `{hi_s}`"
                            )
                        rhs = inv.rhs.base
                    else:
                        rhs = inv.rhs
                    packed = None
                    rhs_comp = rhs if isinstance(rhs, CompExpr) else None
                    if (isinstance(rhs, CallExpr) and isinstance(rhs.callee, IdentExpr)
                            and rhs.callee.name == "le_bytes" and len(rhs.args) == 2
                            and isinstance(rhs.args[1], CompExpr)):
                        packed = eval_const_int(rhs.args[0], self.tm.consts, self.src)
                        if packed not in (1, 2, 4, 8) or self._array_elem_bytes(param) != 1:
                            raise Ode2LowerErr(f"{self.src}: line {inv.line}: `le_bytes` requires a byte output and width 1, 2, 4 or 8")
                        rhs_comp = rhs.args[1]
                    if rhs_comp is not None:
                        width = packed or 1
                        if rhs_comp.lo is not None and not (isinstance(rhs_comp.lo, IntLit) and rhs_comp.lo.value == 0):
                            raise Ode2LowerErr(f"{self.src}: line {inv.line}: prefix invariant comprehension must start at `0`")
                        if not isinstance(inv.rhs, SliceExpr):
                            rhi_s = format_expr(self._rw_spec_expr(rhs_comp.hi, env_types, sl_map))
                            count = self._prefix_elements(inv, invs, ctx, width, rhi_s)
                            if rhi_s != count:
                                raise Ode2LowerErr(
                                    f"{self.src}: line {inv.line}: prefix comprehension upper bound `{rhi_s}` must match left slice bound "
                                    f"`{hi_s}` expressed in elements (`{count}`)"
                                )
                        else:
                            count = self._prefix_elements(inv, invs, ctx, width)
                            n = eval_const_int(rhs_comp.hi, self.tm.consts, self.src)
                            if n is None or n * width != self._array_const_len(param):
                                raise Ode2LowerErr(
                                    f"{self.src}: line {inv.line}: slice a full output or give the prefix directly "
                                    f"with `for {rhs_comp.var} in 0..{count}`"
                                )
                        # A simple copy of f(args)[k] names the same sequence as f(args).
                        if (
                            packed is None and isinstance(rhs_comp.body, IndexExpr)
                            and isinstance(rhs_comp.body.base, CallExpr)
                            and isinstance(rhs_comp.body.idx, IdentExpr)
                            and rhs_comp.body.idx.name == rhs_comp.var
                            and rhs_comp.var not in self._free_vars(rhs_comp.body.base, set())
                        ):
                            rhs_s = format_expr(self._rw_spec_expr(rhs_comp.body.base, env_types, {}, fold_consts=True, flat_structs=ctx["flat_structs"]))
                            writes.append((buf_nm, "prefix", hi_s, rhs_s))
                            continue
                        norm_b = (packed, self._norm_comp_body(rhs_comp, env_types))
                        known = self._fn_out_comp.get((fn_name, buf_nm))
                        if known and known[2] == norm_b:
                            writes.append((buf_nm, "prefix", count, f"{known[0]}({known[1]})"))
                            continue
                        n_el = self._array_const_len(param)
                        eb = self._array_elem_bytes(param)
                        if not n_el or n_el < 0 or eb not in (1, 2, 4, 8) or n_el % width:
                            raise Ode2LowerErr(
                                f"{self.src}: line {inv.line}: prefix comprehension invariant on `{buf_nm}` requires a fixed-size buffer of whole elements"
                            )
                        # Capture function parameters AND stable scalar locals (not local arrays/structs/loop-mutated vars).
                        cap_vars = []
                        bad_caps = []
                        for v in self._free_vars(rhs_comp.body, {rhs_comp.var}):
                            if v in param_types:
                                cap_vars.append((v, param_types[v]))
                            elif v in env_types:
                                vt = env_types[v]
                                vb = vt.base.base if isinstance(vt.base, PredType) else vt.base
                                if isinstance(vb, IntType) or (isinstance(vb, PrimType) and vb.name == "bool"):
                                    cap_vars.append((v, vt))
                                else:
                                    bad_caps.append(v)
                        if bad_caps:
                            raise Ode2LowerErr(
                                f"{self.src}: line {inv.line}: prefix comprehension invariant on `{buf_nm}` captures local buffer/struct "
                                f"{', '.join(bad_caps)}; express it using parameters or a named `spec fn` (`{buf_nm}[0..{hi_s}] == f(...)[0..{hi_s}]`)"
                            )
                        free_vs = [v for v, _ in cap_vars]
                        cap_env = dict(param_types)
                        for v, vt in cap_vars:
                            cap_env[v] = vt
                        ckey = (fn_name, buf_nm, norm_b, tuple(free_vs))
                        if ckey not in self._inv_comp_cache:
                            self._inv_comp_cache[ckey] = self._sequence_spec(
                                fn_name, buf_nm, rhs_comp, n_el // width, cap_env, free_vs, packed, prefix=True
                            )
                        dname, cargs = self._inv_comp_cache[ckey]
                        writes.append((buf_nm, "prefix", count, f"{dname}({cargs})"))
                        continue
                    def _is_local_buf(v):
                        if v not in env_types or v in param_types or v in ctx["flat_structs"]:
                            return False
                        b = env_types[v].base
                        return isinstance(b, ArrayType) or (isinstance(b, NamedType) and b.name in self.tm.structs)
                    bad_rhs_locals = [v for v in self._free_vars(rhs, set()) if _is_local_buf(v)]
                    if bad_rhs_locals:
                        nm = bad_rhs_locals[0]
                        raise Ode2LowerErr(
                            f"{self.src}: line {inv.line}: output-prefix invariant `{format_expr(inv)}` "
                            f"cannot reference local buffer `{nm}` on the right-hand side; "
                            f"express `{buf_nm}[0..{hi_s}]` via a `spec fn` over contract inputs"
                        )
                    rhs_s = format_expr(self._rw_spec_expr(rhs, env_types, {}, fold_consts=True, flat_structs=ctx["flat_structs"]))
                    count = self._prefix_elements(inv, invs, ctx, self._spec_le_bytes_width(rhs))
                    writes.append((buf_nm, "prefix", count, rhs_s))
                    continue
            if isinstance(inv, BinExpr) and inv.op == '!=':
                raise Ode2LowerErr(
                    f"{self.src}: line {inv.line}: `invariant` cannot state `!=` (`{format_expr(inv)}`); "
                    "only for a value known to be 0 or 1, `x != 1` means `x == 0` and `x != 0` means `x == 1`. "
                    "For other values, state the relation that holds on this path."
                )
            if isinstance(inv, BinExpr) and inv.op == '||':
                raise Ode2LowerErr(
                    f"{self.src}: line {inv.line}: `invariant` cannot use disjunction `||` (`{format_expr(inv)}`); "
                    "this proof form accepts a conjunction of facts, not a choice between facts. "
                    "A conditional value in a `spec fn` can occur in an equality."
                )
            if isinstance(inv, BinExpr) and inv.op == '==' and any(
                isinstance(side, (CompExpr, ListExpr)) for side in (inv.lhs, inv.rhs)
            ):
                raise Ode2LowerErr(
                    f"{self.src}: line {inv.line}: list equality in a scalar invariant is not supported: "
                    f"`{format_expr(inv)}`. A prefix `out[0..i] == ...` describes bytes already written, "
                    "not agreement on a remaining suffix. State the relation between the scalar loop states instead."
                )
            bad_locals = [
                v for v in self._free_vars(inv, set())
                if v in env_types and v not in param_types and v not in ctx["flat_structs"]
                and (
                    isinstance(env_types[v].base, ArrayType)
                    or (isinstance(env_types[v].base, NamedType) and env_types[v].base.name in self.tm.structs)
                )
            ]
            if bad_locals:
                nm = bad_locals[0]
                raise Ode2LowerErr(
                    f"{self.src}: line {inv.line}: local buffer/struct `{nm}` cannot be named in `invariant` "
                    f"(only scalar locals and contract buffer parameters are visible there). If `{nm}` changes, "
                    "carry the changing fields in scalar `var`s and update them each iteration. "
                    f"If a contracted helper filled `{nm}` before the loop and the loop only reads it, "
                    "its value survives automatically; omit it from the invariant."
                )
            maintains.append(format_expr(self._rw_spec_expr(inv, env_types, sl_map, fold_consts=True, flat_structs=ctx["flat_structs"])))
        return maintains, writes

    @staticmethod
    def _scope(ctx):
        return dict(ctx, env_types=dict(ctx['env_types']), flat_structs=set(ctx['flat_structs']),
                    soa_arrays=dict(ctx['soa_arrays']), slice_len_map=dict(ctx['slice_len_map']),
                    param_types=dict(ctx['param_types']))

    def _bind(self, ctx, st, name):
        ctx['slice_len_map'].pop(name, None)
        ctx['param_types'].pop(name, None)
        ctx['env_types'][name] = self.tm.fn_local_types[ctx['fn_name']][id(st)]
        ctx['flat_structs'].discard(name)
        ctx['soa_arrays'].pop(name, None)
        layout = self.tm.fn_soa_arrays[ctx['fn_name']].get(id(st))
        if layout is not None:
            ctx['soa_arrays'][name] = layout

    def _lower_block_ir(self, blk, ctx, arch):
        ctx = self._scope(ctx)
        out = []
        for st in blk.stmts:
            ln = st.line
            if isinstance(st, LetStmt):
                on_stk = self._is_frame_on(st.storage, arch)
                hty = self._hl_type_str(st.ty)
                out.append(H.LetStmt(st.name, hty, self._lower_expr_ir(st.expr, ctx), False, ln, on_stack=on_stk))
                self._bind(ctx, st, st.name)
            elif isinstance(st, VarStmt):
                on_stk = self._is_frame_on(st.storage, arch)
                rty = st.ty
                b = rty.base
                if isinstance(b, ArrayType):
                    self._bind(ctx, st, st.name)
                    if st.init is not None:
                        raise Ode2LowerErr(
                            f"{self.src}: line {ln}: local array `var {st.name}` cannot take an aggregate initializer; "
                            f"declare `var {st.name}: ...` and store elements explicitly"
                        )
                    if st.name in ctx["soa_arrays"]:
                        sl, n = ctx["soa_arrays"][st.name]
                        for fl in sl.fields:
                            out.append(H.BufStmt(f"{st.name}__{fl.name}", n * fl.elem_bytes, max(fl.elem_bytes, rty.align, 1), ln))
                    else:
                        nbytes, al, _ = type_byte_size(rty, self.tm.structs, self.tm.consts, self.src)
                        out.append(H.BufStmt(st.name, nbytes, max(al, rty.align, 1), ln))
                elif isinstance(b, NamedType) and b.name in self.tm.structs:
                    sl = self.tm.structs[b.name]
                    if id(st) in ctx["addr_taken"] or not sl.all_scalar:
                        if st.init is not None:
                            raise Ode2LowerErr(
                                f"{self.src}: line {ln}: address-taken struct `var {st.name}` cannot take an aggregate initializer; "
                                f"assign fields explicitly after declaration"
                            )
                        out.append(H.BufStmt(st.name, sl.total_bytes, max(sl.align, rty.align, 1), ln))
                        self._bind(ctx, st, st.name)
                    else:
                        init_map = {k: v for k, v in st.init.fields} if isinstance(st.init, StructLitExpr) else {}
                        for fl in sl.fields:
                            iv = self._lower_expr_ir(init_map[fl.name], ctx) if fl.name in init_map else H.Num(0, ln)
                            out.append(H.LetStmt(f"{st.name}__{fl.name}", "u64", iv, True, ln, on_stack=on_stk))
                        self._bind(ctx, st, st.name)
                        ctx["flat_structs"].add(st.name)
                else:
                    hty = self._hl_type_str(rty)
                    iv = self._lower_expr_ir(st.init, ctx) if st.init is not None else H.Num(0, ln)
                    out.append(H.LetStmt(st.name, hty, iv, True, ln, on_stack=on_stk))
                    self._bind(ctx, st, st.name)
            elif isinstance(st, AssignStmt):
                val_ir = self._lower_expr_ir(st.expr, ctx)
                tgt = st.target
                if isinstance(tgt, IdentExpr):
                    out.append(H.AssignStmt(tgt.name, ":=", val_ir, ln))
                elif isinstance(tgt, CallExpr) and isinstance(tgt.callee, FieldExpr) and isinstance(tgt.callee.base, IdentExpr) and tgt.callee.field in ("u32", "u64", "u32x4", "u32x16") and len(tgt.args) == 1:
                    out.append(H.StoreStmt(tgt.callee.base.name, self._lower_expr_ir(tgt.args[0], ctx), tgt.callee.field, val_ir, ln))
                elif isinstance(tgt, FieldExpr):
                    if isinstance(tgt.base, IndexExpr) and isinstance(tgt.base.base, IdentExpr) and tgt.base.base.name in ctx["soa_arrays"]:
                        anm = tgt.base.base.name
                        sl, _ = ctx["soa_arrays"][anm]
                        fl = sl.field_map[tgt.field]
                        self._ir_strided_store(f"{anm}__{fl.name}", self._lower_expr_ir(tgt.base.idx, ctx), val_ir, fl.elem_bytes, ln, out)
                    elif isinstance(tgt.base, IdentExpr) and tgt.base.name in ctx["flat_structs"]:
                        out.append(H.AssignStmt(f"{tgt.base.name}__{tgt.field}", ":=", val_ir, ln))
                    elif isinstance(tgt.base, IdentExpr) and tgt.base.name in ctx["env_types"]:
                        sn = _base_struct_name(ctx["env_types"][tgt.base.name])
                        if sn and sn in self.tm.structs and tgt.field in self.tm.structs[sn].field_map:
                            fl = self.tm.structs[sn].field_map[tgt.field]
                            self._ir_off_store(tgt.base.name, H.Num(fl.offset, ln), val_ir, fl.elem_bytes, ln, out)
                        else:
                            raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported field store target `{tgt.field}`")
                    else:
                        raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported field store target")
                elif isinstance(tgt, IndexExpr) and isinstance(tgt.base, IdentExpr):
                    bnm = tgt.base.name
                    eb = self._array_elem_bytes(ctx["env_types"].get(bnm))
                    self._ir_strided_store(bnm, self._lower_expr_ir(tgt.idx, ctx), val_ir, eb, ln, out)
                else:
                    raise Ode2LowerErr(f"{self.src}: line {ln}: unsupported assignment target `{tgt}`")
            elif isinstance(st, ExprStmt):
                out.append(H.ExprStmt(self._lower_expr_ir(st.expr, ctx), ln))
            elif isinstance(st, IfStmt):
                eb = (self._lower_block_ir(Block([st.else_blk], line=st.else_blk.line), ctx, arch)
                      if isinstance(st.else_blk, IfStmt)
                      else (self._lower_block_ir(st.else_blk, ctx, arch) if isinstance(st.else_blk, Block) else []))
                out.append(H.IfStmt(self._lower_cond_ir(st.cond, ctx), self._lower_block_ir(st.then_blk, ctx, arch), eb, ln))
            elif isinstance(st, (ForStmt, UnrollStmt)):
                inner = self._scope(ctx)
                self._bind(inner, st, st.var)
                expand = isinstance(st, UnrollStmt)
                m_l, w_l = ([], []) if expand else self._lower_loop_clauses_ir(st.invariants, inner)
                dec_s = None if expand or st.decreases is None else format_expr(self._rw_spec_expr(
                    st.decreases, inner['env_types'], inner['slice_len_map'], fold_consts=True, flat_structs=inner['flat_structs']))
                out.append(H.ForStmt(st.var, self._lower_expr_ir(st.lo, ctx), self._lower_expr_ir(st.hi, ctx),
                                     1 if expand else st.step, expand, m_l, w_l, dec_s, self._lower_block_ir(st.body, inner, arch), ln))
            elif isinstance(st, WhileStmt):
                m_l, w_l = self._lower_loop_clauses_ir(st.invariants, ctx)
                dec_s = format_expr(self._rw_spec_expr(st.decreases, ctx["env_types"], ctx["slice_len_map"], fold_consts=True, flat_structs=ctx["flat_structs"])) if st.decreases is not None else None
                out.append(H.WhileStmt(self._lower_cond_ir(st.cond, ctx), m_l, w_l, dec_s, self._lower_block_ir(st.body, ctx, arch), ln))
            elif isinstance(st, JoinStmt):
                m_l, w_l = self._lower_loop_clauses_ir(st.invariants, ctx)
                env_types = ctx["env_types"]
                param_types = ctx.get("param_types", env_types)
                mentioned = []
                for inv in st.invariants:
                    for v in self._free_vars(inv, set()):
                        if v in env_types and v not in param_types and v not in mentioned:
                            mentioned.append(v)
                for v in mentioned:
                    bt = env_types[v].base
                    if isinstance(bt, PredType):
                        bt = bt.base
                    if isinstance(bt, IntType) and bt.name in ("u8", "u16", "u32"):
                        ub = (1 << INT_BITS[bt.name]) - 1
                        for f_str in (f"0 <= {v}", f"{v} <= {ub}"):
                            if f_str not in m_l:
                                m_l.append(f_str)
                out.append(H.JoinStmt(m_l, w_l, ln))
            elif isinstance(st, BreakStmt):
                out.append(H.BreakStmt(ln))
            elif isinstance(st, ContinueStmt):
                out.append(H.ContinueStmt(ln))
            elif isinstance(st, ReturnStmt):
                out.append(H.ReturnStmt(self._lower_expr_ir(st.expr, ctx) if st.expr is not None else None, ln))
            elif isinstance(st, DropStmt):
                pass
            elif isinstance(st, TargetBlockStmt):
                if arch is None or st.arch == arch:
                    out.extend(self._lower_block_ir(st.body, ctx, arch))
            elif isinstance(st, Block):
                out.append(H.BlockStmt(self._lower_block_ir(st, ctx, arch), ln))
            else:
                raise Ode2LowerErr(
                    f"{self.src}: line {ln}: `{type(st).__name__}` is not permitted mixed with structured statements "
                    f"(use separate top-level `for <arch> asm {{ ... }}` arms)"
                )
        return out

    def _lower_fn_record(self, fn):
        prev_src = self.src
        self.src = getattr(fn, "_src", prev_src)
        try:
            return self._lower_fn_record_inner(fn)
        finally:
            self.src = prev_src

    def _lower_fn_record_inner(self, fn):
        env_types = {p.name: p.ty for p in fn.params}
        word_mode = self._fn_is_word_mode(fn)
        hl_params = []
        ocl_params = []
        slice_len_map = {}
        out_caps = set()
        mut_caps = set()
        writable_bufs = set()

        for p in fn.params:
            b = p.ty.base
            ocl_params.append(f"{p.name}: {format_type(self._rw_spec_type(p.ty))}")
            if isinstance(b, RefType):
                ib = b.inner.base
                if isinstance(ib, SliceType):
                    ln_nm = f"{p.name}_len"
                    slice_len_map[p.name] = ln_nm
                    hl_params.append((p.name, f"{ln_nm} bytes"))
                    hl_params.append((ln_nm, "u64"))
                elif isinstance(ib, ArrayType):
                    n_el = eval_const_int(ib.length, self.tm.consts, self.src)
                    if word_mode and isinstance(ib.elem.base, IntType) and ib.elem.base.name == "u32" and n_el is not None:
                        hl_params.append((p.name, f"{n_el} u32"))
                    else:
                        nbytes, _, _ = type_byte_size(b.inner, self.tm.structs, self.tm.consts, self.src)
                        hl_params.append((p.name, f"{nbytes} bytes"))
                elif isinstance(ib, NamedType) and ib.name in self.tm.structs:
                    sl = self.tm.structs[ib.name]
                    hl_params.append((p.name, f"{sl.total_bytes} bytes"))
                else:
                    nbytes, _, _ = type_byte_size(b.inner, self.tm.structs, self.tm.consts, self.src)
                    hl_params.append((p.name, f"{nbytes} bytes"))
                if b.mode == "out":
                    out_caps.add(p.name); writable_bufs.add(p.name)
                elif b.mode == "mut":
                    mut_caps.add(p.name); writable_bufs.add(p.name)
            else:
                if isinstance(b, PrimType) and b.name in ("u32x4", "u32x16"):
                    hl_params.append((p.name, b.name))
                else:
                    hl_params.append((p.name, "u64"))

        if fn.extern_abi is None and len(out_caps) > 1:
            names = ", ".join(p.name for p in fn.params if p.name in out_caps)
            raise Ode2LowerErr(
                f"{self.src}: line {fn.line}: callable `fn {fn.name}` has {len(out_caps)} `&out` parameters ({names}), "
                f"but a callable `fn` may write at most one `&out` buffer/struct; pack multiple outputs into one `struct` "
                f"(e.g. `struct Pair {{ ... }}`), split into one helper per output, or use `inline fn`"
            )

        ocl_clauses = []
        explicit_stack = False
        stack_budget = None
        base_needs = set()
        sf_groups = {}
        sf_lines = {}
        ro_fixed_caps = {
            p.name for p in fn.params
            if isinstance(p.ty.base, RefType) and p.ty.base.mode == "ref"
            and not isinstance(p.ty.base.inner.base, SliceType)
        }
        ret_var = (fn.ret.name if (fn.ret is not None and fn.ret.name) else "result")
        ret_eq_line = None
        ret_below_from_ensures = None

        def _is_scalar_param_or_len(ex):
            if isinstance(ex, IntLit):
                return True
            if isinstance(ex, IdentExpr):
                if ex.name in env_types:
                    return not isinstance(env_types[ex.name].base, RefType)
                return ex.name in self.tm.consts
            if isinstance(ex, FieldExpr) and ex.field == "len" and isinstance(ex.base, IdentExpr):
                return ex.base.name in slice_len_map
            if isinstance(ex, UnaryExpr) and ex.op == "-":
                return _is_scalar_param_or_len(ex.expr)
            if isinstance(ex, BinExpr) and ex.op in ("+", "-"):
                return _is_scalar_param_or_len(ex.lhs) and _is_scalar_param_or_len(ex.rhs)
            if isinstance(ex, BinExpr) and ex.op == "*":
                l_c = eval_const_int(ex.lhs, self.tm.consts, self.src)
                r_c = eval_const_int(ex.rhs, self.tm.consts, self.src)
                if l_c is not None and _is_scalar_param_or_len(ex.rhs):
                    return True
                if r_c is not None and _is_scalar_param_or_len(ex.lhs):
                    return True
            return False

        def _check_requires_admissible(e):
            if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name in ("aligned", "disjoint"):
                return
            if isinstance(e, BinExpr) and e.op in ("==", "<=", "<", ">=", ">"):
                if _is_scalar_param_or_len(e.lhs) and _is_scalar_param_or_len(e.rhs):
                    return
                es = format_expr(e)
                def _find_bad(x):
                    if isinstance(x, FieldExpr) and x.field != "len":
                        return (
                            f"struct field read `{format_expr(x)}` is not allowed in `requires` "
                            f"(only constant bounds `p.f < CONST` on fixed read-only `&Struct` are supported; "
                            f"to relate a field to another input, pass its value as a scalar and state the same "
                            f"linear `requires` on that scalar, not just a constant bound)"
                        )
                    if isinstance(x, IndexExpr):
                        return f"buffer indexing `{format_expr(x)}` is not allowed in `requires` (pass loaded scalars with linear bounds instead)"
                    if isinstance(x, CallExpr):
                        cnm = format_expr(x.callee)
                        return (
                            f"call to `{cnm}(...)` is not allowed in `requires` "
                            f"(passing a plain scalar parameter does not preserve equality with `{cnm}(...)`; "
                            f"establish the relation via a helper `ensures` postcondition or compute it inside the helper)"
                        )
                    if isinstance(x, BinExpr):
                        if x.op in ("||", "&&"):
                            return f"boolean `{x.op}` is not allowed in `requires` (write separate `requires` clauses)"
                        if x.op in ("%", "/", "&", "|", "^", "<<", ">>", "*%"):
                            return f"operator `{x.op}` is not linear in `requires` (use `aligned(p, A)` for alignment)"
                        return _find_bad(x.lhs) or _find_bad(x.rhs)
                    if isinstance(x, UnaryExpr):
                        return _find_bad(x.expr)
                    return None
                why = _find_bad(e.lhs) or _find_bad(e.rhs) or "not a linear comparison over numeric parameters, slice `.len`, and integer constants"
                raise Ode2LowerErr(f"{self.src}: line {e.line}: unsupported `requires {es}` in `fn {fn.name}`: {why}")
            raise Ode2LowerErr(
                f"{self.src}: line {e.line}: unsupported `requires {format_expr(e)}` in `fn {fn.name}` "
                f"(`requires` accepts `aligned(p, A)`, `disjoint(...)`, or linear comparisons `==`, `<=`, `<`, `>=`, `>` over scalar parameters, `.len`, and constants)"
            )

        def _fmt_buf_bound(kw, nm, off, sz, eff_bd):
            return f"{kw} {nm}[{off}] < {eff_bd}" if sz == 1 else f"{kw} {nm}.u{sz * 8}({off}) < {eff_bd}"

        def _cap_total_and_elem(nm):
            ty = env_types.get(nm)
            if not (ty and isinstance(ty.base, RefType)):
                return None, None
            ib = ty.base.inner.base
            if isinstance(ib, NamedType) and ib.name in self.tm.structs:
                return self.tm.structs[ib.name].total_bytes, 1
            if isinstance(ib, ArrayType):
                n_el = eval_const_int(ib.length, self.tm.consts, self.src)
                eb = self._array_elem_bytes(ty.base.inner)
                if n_el is not None and eb in (1, 2, 4, 8):
                    return n_el * eb, eb
            return None, None

        def _try_lower_buf_bound(e, caps, kw):
            if not (isinstance(e, BinExpr) and e.op in ("<", "<=")):
                return None
            nm = off_v = sz_v = None
            lhs = e.lhs
            if isinstance(lhs, FieldExpr) and isinstance(lhs.base, IdentExpr) and lhs.base.name in caps:
                snm = lhs.base.name
                sn = _base_struct_name(env_types[snm])
                if sn and sn in self.tm.structs and lhs.field in self.tm.structs[sn].field_map:
                    fl = self.tm.structs[sn].field_map[lhs.field]
                    fb = fl.ty.base.base if isinstance(fl.ty.base, PredType) else fl.ty.base
                    if isinstance(fb, (IntType, PrimType)) and fl.elem_bytes in (1, 2, 4, 8):
                        nm, off_v, sz_v = snm, fl.offset, fl.elem_bytes
            elif (
                isinstance(lhs, CallExpr)
                and isinstance(lhs.callee, FieldExpr)
                and isinstance(lhs.callee.base, IdentExpr)
                and lhs.callee.base.name in caps
                and lhs.callee.field in ("u16", "u32", "u64")
                and len(lhs.args) == 1
            ):
                nm = lhs.callee.base.name
                off_v = eval_const_int(lhs.args[0], self.tm.consts, self.src)
                sz_v = {"u16": 2, "u32": 4, "u64": 8}[lhs.callee.field]
            elif isinstance(lhs, IndexExpr) and isinstance(lhs.base, IdentExpr) and lhs.base.name in caps:
                nm = lhs.base.name
                _, eb_v = _cap_total_and_elem(nm)
                idx_v = eval_const_int(lhs.idx, self.tm.consts, self.src)
                if idx_v is not None and eb_v in (1, 2, 4, 8):
                    off_v, sz_v = idx_v * eb_v, eb_v
            if nm is None:
                return None
            bd_v = eval_const_int(e.rhs, self.tm.consts, self.src)
            if bd_v is None:
                if kw == 'ensures':
                    raise Ode2LowerErr(
                        f"{self.src}: line {e.line}: unsupported `ensures {format_expr(e)}` in `fn {fn.name}`: "
                        f"the upper bound for `{format_expr(lhs)}` must be a compile-time integer. "
                        f"A constant cap does not establish this relation to `{format_expr(e.rhs)}`."
                    )
                return None
            eff_bd = bd_v + 1 if e.op == "<=" else bd_v
            if eff_bd <= 0:
                raise Ode2LowerErr(
                    f"{self.src}: line {e.line}: `{kw} {format_expr(e)}` in `fn {fn.name}` must have a positive exclusive upper bound"
                )
            total_b, _ = _cap_total_and_elem(nm)
            if off_v is None or off_v < 0 or (total_b is not None and off_v + sz_v > total_b):
                raise Ode2LowerErr(
                    f"{self.src}: line {e.line}: `{kw} {format_expr(e)}` in `fn {fn.name}` accesses byte +{off_v} ({sz_v} B) "
                    f"outside `{nm}` ({total_b} B)"
                )
            return _fmt_buf_bound(kw, nm, off_v, sz_v, eff_bd)

        for cl in fn.contracts:
            if cl.kind == "requires":
                for e in cl.items:
                    cl_b = _try_lower_buf_bound(e, ro_fixed_caps, "requires")
                    if cl_b is not None:
                        if cl_b not in ocl_clauses:
                            ocl_clauses.append(cl_b)
                        continue
                    _check_requires_admissible(e)
                    ocl_clauses.append(f"requires {format_expr(self._rw_spec_expr(e, env_types, fold_consts=True))}")
            elif cl.kind == "reveal":
                for e in cl.items:
                    ocl_clauses.append(f"reveal {format_expr(self._rw_spec_expr(e, env_types))}")
            elif cl.kind == "decreases":
                ocl_clauses.append(f"decreases {format_expr(self._rw_spec_expr(cl.items[0], env_types))}")
            elif cl.kind == "stack":
                explicit_stack = True
                v = eval_const_int(cl.items[0], self.tm.consts, self.src)
                if v is not None:
                    stack_budget = v
                ocl_clauses.append(f"stack({format_expr(self._rw_spec_expr(cl.items[0], env_types))})")
            elif cl.kind == "needs":
                base_needs.update(cl.items)
                ocl_clauses.append(f"needs({', '.join(cl.items)})")
            elif cl.kind == "ensures":
                for e in cl.items:
                    # Fold `ensures result < K` / `ensures result <= K` into return refinement bound `u64<0..B>`
                    if fn.ret is not None and isinstance(e, BinExpr) and e.op in ("<", "<=") and isinstance(e.lhs, IdentExpr) and e.lhs.name == ret_var:
                        kv = eval_const_int(e.rhs, self.tm.consts, self.src)
                        if kv is not None and kv >= 0:
                            ub = kv if e.op == "<" else kv + 1
                            if 0 < ub < (1 << 64):
                                ret_below_from_ensures = ub if ret_below_from_ensures is None else min(ret_below_from_ensures, ub)
                                continue
                    if isinstance(e, BinExpr) and e.op == "==" and isinstance(e.lhs, IdentExpr):
                        lnm = e.lhs.name
                        if fn.ret is None and lnm == "result":
                            raise Ode2LowerErr(
                                f"{self.src}: line {e.line}: `fn {fn.name}` (declared at line {fn.line}) has `ensures result == ...` "
                                f"but omits a return type (`-> u64` / `-> trace u64` / `-> bool`) in its signature"
                            )
                        if fn.ret is not None and lnm == ret_var:
                            if ret_eq_line is not None:
                                raise Ode2LowerErr(
                                    f"{self.src}: line {e.line}: duplicate `ensures {ret_var} == ...` in `fn {fn.name}` "
                                    f"(first specified at line {ret_eq_line}; declare one canonical `{ret_var} == EXPR` postcondition)"
                                )
                            ret_eq_line = e.line
                            rhs_e = self._rw_spec_expr(e.rhs, env_types)
                            # Lower boolean comparison `ensures result == (A op B)` via a named `spec fn`
                            # so callers hold `v == __ode2_bool_...` without forcing a branch at the call site.
                            if (isinstance(rhs_e, BinExpr) and rhs_e.op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||")) or (
                                isinstance(rhs_e, UnaryExpr) and rhs_e.op == "!"
                            ):
                                self._comp_seq += 1
                                bname = f"__ode2_bool_{fn.name}_{self._comp_seq}"
                                free_vs = [v for v in self._free_vars(e.rhs, set()) if v in env_types]
                                bparams = ", ".join(f"{v}: {format_type(self._rw_spec_type(env_types[v]))}" for v in free_vs)
                                bargs = ", ".join(free_vs)
                                cond_s = format_expr(rhs_e)
                                self.extra_spec_fns.append(
                                    f"spec fn {bname}({bparams}) -> nat {{\n    if {cond_s} {{ 1 }} else {{ 0 }}\n}}"
                                )
                                ocl_clauses.append(f"ensures {ret_var} == {bname}({bargs})")
                                continue
                            ocl_clauses.append(f"ensures {ret_var} == {format_expr(rhs_e)}")
                            continue
                        if (
                            (lnm in out_caps or lnm in mut_caps) and not word_mode
                            and isinstance(e.rhs, CallExpr) and isinstance(e.rhs.callee, IdentExpr)
                            and e.rhs.callee.name == "le_bytes" and len(e.rhs.args) == 2
                            and isinstance(e.rhs.args[1], CompExpr)
                        ):
                            eb_v = eval_const_int(e.rhs.args[0], self.tm.consts, self.src)
                            comp_e = e.rhs.args[1]
                            lo_el = eval_const_int(comp_e.lo, self.tm.consts, self.src)
                            n_el = eval_const_int(comp_e.hi, self.tm.consts, self.src)
                            if eb_v not in (1, 2, 4, 8) or lo_el != 0 or n_el is None or n_el <= 0:
                                raise Ode2LowerErr(
                                    f"{self.src}: line {e.line}: `ensures {lnm} == le_bytes(eb, [...])` requires `eb` in {{1,2,4,8}} and comprehension `0..N`"
                                )
                            free_vs = [v for v in self._free_vars(comp_e, {comp_e.var}) if v in env_types]
                            dname, cargs = self._sequence_spec(fn.name, lnm, comp_e, n_el, env_types, free_vs, eb_v)
                            norm_b = (eb_v, self._norm_comp_body(comp_e, env_types))
                            self._fn_out_comp[(fn.name, lnm)] = (dname, cargs, norm_b)
                            ocl_clauses.append(f"ensures {lnm} == {dname}({cargs})")
                            continue
                        if (
                            (lnm in out_caps or lnm in mut_caps) and not word_mode
                            and isinstance(e.rhs, CallExpr) and isinstance(e.rhs.callee, IdentExpr)
                            and e.rhs.callee.name == "le_bytes" and len(e.rhs.args) == 2
                            and isinstance(e.rhs.args[1], ListExpr) and len(e.rhs.args[1].elems) > 0
                        ):
                            eb_v = eval_const_int(e.rhs.args[0], self.tm.consts, self.src)
                            elems_e = e.rhs.args[1].elems
                            if eb_v not in (1, 2, 4, 8):
                                raise Ode2LowerErr(
                                    f"{self.src}: line {e.line}: `ensures {lnm} == le_bytes(eb, [...])` requires `eb` in {{1,2,4,8}}"
                                )
                            self._comp_seq += 1
                            ename = f"__ode2_elem_{fn.name}_{lnm}_{self._comp_seq}"
                            dname = f"__ode2_seq_{fn.name}_{lnm}_{self._comp_seq}"
                            free_vs = [v for v in self._free_vars(e.rhs.args[1], set()) if v in env_types]
                            fparams = ", ".join(f"{v}: {format_type(self._rw_spec_type(env_types[v]))}" for v in free_vs)
                            eparams = f"{fparams}, __i: nat" if fparams else "__i: nat"
                            eargs = f"{', '.join(free_vs)}, __i" if free_vs else "__i"
                            rw_elems = [format_expr(self._rw_spec_expr(el, env_types)) for el in elems_e]
                            ebody = rw_elems[-1]
                            for k_el in range(len(rw_elems) - 2, -1, -1):
                                ebody = f"if __i == {k_el} {{ {rw_elems[k_el]} }} else {{ {ebody} }}"
                            elem_ty_nm = {1: "u8", 2: "u16", 4: "u32", 8: "u64"}[eb_v]
                            self.extra_spec_fns.append(
                                f"spec fn {ename}({eparams}) -> {elem_ty_nm} {{\n    {ebody}\n}}"
                            )
                            self.extra_spec_fns.append(
                                f"spec fn {dname}({fparams}) -> [u8; {len(rw_elems) * eb_v}] {{\n    le_bytes({eb_v}, [{ename}({eargs}) for __i in 0..{len(rw_elems)}])\n}}"
                            )
                            cargs = ", ".join(free_vs)
                            ocl_clauses.append(f"ensures {lnm} == {dname}({cargs})")
                            continue
                        if (lnm in out_caps or lnm in mut_caps) and not word_mode and isinstance(e.rhs, CompExpr):
                            eb = self._array_elem_bytes(env_types[lnm])
                            if eb not in (1, 2, 4, 8):
                                raise Ode2LowerErr(f"{self.src}: line {e.line}: unsupported comprehension element width {eb} on `{lnm}`")
                            lo_el = eval_const_int(e.rhs.lo, self.tm.consts, self.src)
                            n_el = eval_const_int(e.rhs.hi, self.tm.consts, self.src)
                            if lo_el != 0 or n_el is None or n_el <= 0:
                                raise Ode2LowerErr(f"{self.src}: line {e.line}: `ensures {lnm} == [...]` comprehension must range `0..N` with positive constant `N`")
                            free_vs = [v for v in self._free_vars(e.rhs, {e.rhs.var}) if v in env_types]
                            dname, cargs = self._sequence_spec(fn.name, lnm, e.rhs, n_el, env_types, free_vs)
                            norm_b = (None, self._norm_comp_body(e.rhs, env_types))
                            self._fn_out_comp[(fn.name, lnm)] = (dname, cargs, norm_b)
                            ocl_clauses.append(f"ensures {lnm} == {dname}({cargs})")
                            continue
                        if lnm in out_caps or lnm in mut_caps:
                            ocl_clauses.append(f"ensures {format_expr(self._rw_spec_expr(e, env_types))}")
                            continue
                    cl_b = _try_lower_buf_bound(e, out_caps, "ensures")
                    if cl_b is not None:
                        if cl_b not in ocl_clauses:
                            ocl_clauses.append(cl_b)
                        continue
                    if isinstance(e, BinExpr) and e.op == "==" and isinstance(e.lhs, FieldExpr) and isinstance(e.lhs.base, IdentExpr):
                        snm = e.lhs.base.name
                        if snm in out_caps or snm in mut_caps:
                            grp = sf_groups.setdefault(snm, {})
                            if e.lhs.field in grp:
                                first_ln = sf_lines[(snm, e.lhs.field)]
                                raise Ode2LowerErr(
                                    f"{self.src}: line {e.line}: duplicate `ensures` clause for struct field `{snm}.{e.lhs.field}` "
                                    f"(first specified at line {first_ln})"
                                )
                            grp[e.lhs.field] = e.rhs
                            sf_lines[(snm, e.lhs.field)] = e.line
                            continue
                    if (
                        isinstance(e, BinExpr)
                        and e.op == "=="
                        and isinstance(e.lhs, IdentExpr)
                        and e.lhs.name == "result"
                        and ret_var != "result"
                    ):
                        raise Ode2LowerErr(
                            f"{self.src}: line {e.line}: `fn {fn.name}` names its return `{ret_var}` "
                            f"(`-> ({ret_var}: ...)`); write `ensures {ret_var} == ...` instead of `result`"
                        )
                    if (isinstance(e, BinExpr) and e.op in ('<', '<=', '>', '>=')
                            and isinstance(e.lhs, IdentExpr) and e.lhs.name == ret_var):
                        raise Ode2LowerErr(
                            f"{self.src}: line {e.line}: unsupported `ensures {format_expr(e)}` in `fn {fn.name}`: "
                            f"the scalar result contract is an equation `{ret_var} == EXPR`. "
                            "A return refinement such as `-> u64<0..B>` gives a constant bound only, "
                            "not a relation to another input."
                        )
                    raise Ode2LowerErr(
                        f"{self.src}: line {e.line}: unsupported `ensures {format_expr(e)}` in `fn {fn.name}`: "
                        f"`ensures` requires exact equalities (`{ret_var} == EXPR`, `out == EXPR`, or field-by-field `out.field == EXPR`) "
                        f"or constant output field upper bounds (`out.field < B` / `out.u64(off) < B`); "
                        f"a refinement return type (`-> u64<0..B>`) gives a constant bound only. "
                        f"To relate the result to another input, give an exact result equation or check the relation in the caller."
                    )

        # Emit automatic field upper bounds declared via refinements on `&out Struct` (`ensures`)
        # and `&Struct` (`requires`) parameters (e.g. `struct Header { chk: u64<0..2>, ... }` or
        # indexed `struct Fe[B: nat] { l0: u64<0..B>, ... }`).
        for p in fn.params:
            if (p.name in out_caps or p.name in ro_fixed_caps) and isinstance(p.ty.base, RefType) and isinstance(p.ty.base.inner.base, NamedType):
                nt = p.ty.base.inner.base
                if nt.name in self.tm.structs:
                    sl = self.tm.structs[nt.name]
                    kw = "ensures" if p.name in out_caps else "requires"
                    env_c = dict(self.tm.consts)
                    for ip, ia in zip(sl.idx_params, nt.idx_args):
                        iv = eval_const_int(ia, self.tm.consts, self.src)
                        if iv is not None:
                            env_c[ip.name] = iv
                    for fl in sl.fields:
                        if fl.elem_bytes not in (1, 2, 4, 8):
                            continue
                        fb = fl.ty.base.base if isinstance(fl.ty.base, PredType) else fl.ty.base
                        eff_bd = None
                        if isinstance(fb, PrimType) and fb.name == "bool":
                            eff_bd = 2
                        elif isinstance(fb, IntType) and fb.hi is not None:
                            hv = eval_const_int(fb.hi, env_c, self.src)
                            if hv is not None:
                                eff_bd = hv + 1 if fb.inclusive else hv
                        if eff_bd is not None and 0 < eff_bd < (1 << (fl.elem_bytes * 8)):
                            cl_s = _fmt_buf_bound(kw, p.name, fl.offset, fl.elem_bytes, eff_bd)
                            if cl_s not in ocl_clauses:
                                ocl_clauses.append(cl_s)

        if fn.ret is not None and ret_eq_line is None:
            raise Ode2LowerErr(
                f"{self.src}: line {fn.line}: non-void `fn {fn.name}` must declare `ensures {ret_var} == EXPR` in its contract"
            )

        for snm, fmap in sf_groups.items():
            sn = _base_struct_name(env_types[snm])
            if not (sn and sn in self.tm.structs):
                raise Ode2LowerErr(f"{self.src}: line {fn.line}: field postcondition on `{snm}` requires a known `struct` type")
            sl = self.tm.structs[sn]
            missing = [fl.name for fl in sl.fields if fl.name not in fmap]
            if missing:
                raise Ode2LowerErr(
                    f"{self.src}: line {fn.line}: struct postcondition on `{snm}` (`{sn}`) omits field(s) {', '.join(missing)}; "
                    f"specify every field of `{sn}` in `ensures`"
                )
            widths = {fl.elem_bytes for fl in sl.fields}
            if len(widths) != 1 or next(iter(widths)) not in (1, 2, 4, 8):
                raise Ode2LowerErr(
                    f"{self.src}: line {fn.line}: field-by-field `ensures` on `{snm}` (`{sn}`) requires uniform scalar field width "
                    f"(all `u64`, `u32`, `u16`, or `u8`); for small bounded flags/counts, return them from a scalar helper `-> u64<0..N>` so callers keep the tight bound"
                )
            eb = next(iter(widths))
            elem_ty_nm = {1: "u8", 2: "u16", 4: "u32", 8: "u64"}[eb]
            self._comp_seq += 1
            dname = f"__ode2_struct_{fn.name}_{snm}_{self._comp_seq}"
            free_vs = []
            exprs_rw = []
            for fl in sl.fields:
                re_e = fmap[fl.name]
                for v in self._free_vars(re_e, set()):
                    if v in env_types and v not in free_vs:
                        free_vs.append(v)
                exprs_rw.append(self._rw_spec_expr(re_e, env_types))
            fparams = ", ".join(f"{v}: {format_type(self._rw_spec_type(env_types[v]))}" for v in free_vs)
            # Check if all N field postconditions are calls `h(A..., 0..N-1)` differing only in one `0..N-1` arg:
            # - If every arg is a plain IdentExpr/IntLit, emit `[h(A..., __i) for __i in 0..N]` directly so
            #   Core.lean `frameRunOf` holds `h(A..., k)` with zero wrapper.
            # - Otherwise wrap `h(A..., __i)` in `__ode2_elem(free_vs..., __i)` whose args are all plain names
            #   so `frameRunOf` still succeeds for struct-field-derived arguments (`__ode2_rd_u64(a, 0)`).
            def _is_simple_frame_arg(a):
                return isinstance(a, (IdentExpr, IntLit)) or (
                    isinstance(a, FieldExpr) and isinstance(a.base, IdentExpr) and a.field == "len"
                )
            direct_body = None
            direct_all_simple = False
            if len(exprs_rw) == 1 and isinstance(exprs_rw[0], CallExpr):
                c0 = exprs_rw[0]
                direct_body = format_expr(c0)
                direct_all_simple = all(_is_simple_frame_arg(a) for a in c0.args)
            elif len(exprs_rw) > 1 and all(isinstance(e, CallExpr) for e in exprs_rw):
                c0 = exprs_rw[0]
                callee_s = format_expr(c0.callee)
                if all(format_expr(e.callee) == callee_s and len(e.args) == len(c0.args) for e in exprs_rw):
                    diff_pos = [
                        idx for idx in range(len(c0.args))
                        if not all(format_expr(e.args[idx]) == format_expr(c0.args[idx]) for e in exprs_rw)
                    ]
                    if len(diff_pos) == 1:
                        dp = diff_pos[0]
                        if all(isinstance(exprs_rw[k].args[dp], IntLit) and exprs_rw[k].args[dp].value == k for k in range(len(exprs_rw))):
                            args_s = [
                                "__i" if idx == dp else format_expr(c0.args[idx])
                                for idx in range(len(c0.args))
                            ]
                            direct_body = f"{callee_s}({', '.join(args_s)})"
                            direct_all_simple = all(
                                idx == dp or _is_simple_frame_arg(c0.args[idx])
                                for idx in range(len(c0.args))
                            )
            if direct_body is not None and direct_all_simple:
                self.extra_spec_fns.append(
                    f"spec fn {dname}({fparams}) -> [{elem_ty_nm}; {len(exprs_rw)}] {{\n    [{direct_body} for __i in 0..{len(exprs_rw)}]\n}}"
                )
            else:
                ename = f"__ode2_elem_{fn.name}_{snm}_{self._comp_seq}"
                if direct_body is not None:
                    ebody = direct_body
                else:
                    exprs_s = [format_expr(e) for e in exprs_rw]
                    ebody = exprs_s[-1]
                    for k in range(len(exprs_s) - 2, -1, -1):
                        ebody = f"if __i == {k} {{ {exprs_s[k]} }} else {{ {ebody} }}"
                eparams = f"{fparams}, __i: nat" if fparams else "__i: nat"
                eargs = f"{', '.join(free_vs)}, __i" if free_vs else "__i"
                self.extra_spec_fns.append(
                    f"spec fn {ename}({eparams}) -> {elem_ty_nm} {{\n    {ebody}\n}}"
                )
                self.extra_spec_fns.append(
                    f"spec fn {dname}({fparams}) -> [{elem_ty_nm}; {len(exprs_rw)}] {{\n    [{ename}({eargs}) for __i in 0..{len(exprs_rw)}]\n}}"
                )
            ocl_clauses.append(f"ensures {snm} == {dname}({', '.join(free_vs)})")

        ocl_ret = ""
        if fn.ret is not None:
            rw_rty = self._rw_spec_type(fn.ret.ty)
            if ret_below_from_ensures is not None and isinstance(rw_rty.base, IntType):
                old_hi = eval_const_int(rw_rty.base.hi, self.tm.consts, self.src) if rw_rty.base.hi is not None else None
                eff_hi = ret_below_from_ensures if old_hi is None else min(old_hi + (1 if rw_rty.base.inclusive else 0), ret_below_from_ensures)
                lo_e = rw_rty.base.lo if rw_rty.base.lo is not None else IntLit(0, fn.ret.ty.line)
                rw_rty = TypeRef(
                    base=IntType(name=rw_rty.base.name, lo=lo_e, hi=IntLit(eff_hi, fn.ret.ty.line), inclusive=False, line=rw_rty.base.line),
                    trace=rw_rty.trace, align=rw_rty.align, line=rw_rty.line,
                )
            rty = format_type(rw_rty)
            ocl_ret = f" -> ({fn.ret.name}: {rty})" if fn.ret.name else f" -> {rty}"

        ctx = dict(fn_name=fn.name, env_types=env_types, param_types=env_types, slice_len_map=slice_len_map,
                   soa_arrays={}, addr_taken=self._collect_addr_taken(fn.body), flat_structs=set())
        asm_blocks = [st for st in fn.body.stmts if isinstance(st, AsmBlockStmt)]
        tgt_blocks = [st for st in fn.body.stmts if isinstance(st, TargetBlockStmt)]
        impls = {}
        if asm_blocks and len(asm_blocks) == len(fn.body.stmts):
            for ab in asm_blocks:
                if ab.arch in impls:
                    raise Ode2LowerErr(f"{self.src}: line {ab.line}: duplicate `for {ab.arch} asm` block in `fn {fn.name}`")
                ex_cl = []
                if ab.needs:
                    ex_cl.append(f"needs({', '.join(ab.needs)})")
                if ab.stack_expr is not None:
                    ex_cl.append(f"stack({format_expr(self._rw_spec_expr(ab.stack_expr, env_types, slice_len_map))})")
                ct = None
                if ab.calling is not None:
                    parts = []
                    if ab.calling.args:
                        a_s = ", ".join(f"{nm} = {rg}" if rg else nm for nm, rg in ab.calling.args)
                        parts.append(f"args({a_s})")
                    if ab.calling.ret:
                        rs = ", ".join(ab.calling.ret) if isinstance(ab.calling.ret, (list, tuple)) else str(ab.calling.ret)
                        parts.append(f"ret({rs})")
                    if ab.calling.preserves_all:
                        parts.append("preserves_all")
                    elif ab.calling.preserves:
                        parts.append(f"preserves({', '.join(ab.calling.preserves)})")
                    if ab.calling.preserves_vec:
                        parts.append(f"preserves_vec({', '.join(ab.calling.preserves_vec)})")
                    ct = "calling { " + " ".join(parts) + " }"
                impls[ab.arch] = {
                    "arch": ab.arch, "hl": False, "lines": list(ab.raw_lines), "first_line": ab.first_line,
                    "extra_clauses": ex_cl, "calling_text": ct, "portable": False,
                }
        elif tgt_blocks and len(tgt_blocks) == len(fn.body.stmts):
            for tb in tgt_blocks:
                if tb.arch in impls:
                    raise Ode2LowerErr(f"{self.src}: line {tb.line}: duplicate `for {tb.arch}` block in `fn {fn.name}`")
                stmts_ir = self._lower_block_ir(tb.body, ctx, tb.arch)
                ex_cl = [f"needs({', '.join(tb.needs)})"] if tb.needs else []
                impls[tb.arch] = {
                    "arch": tb.arch, "hl": True, "stmts": stmts_ir, "lines": [], "first_line": tb.line,
                    "extra_clauses": ex_cl, "calling_text": None, "portable": False,
                }
        else:
            for arch in ("x86_64", "arm64"):
                stmts_ir = self._lower_block_ir(fn.body, ctx, arch)
                impls[arch] = {
                    "arch": arch, "hl": True, "stmts": stmts_ir, "lines": [], "first_line": fn.line,
                    "extra_clauses": [], "calling_text": None, "portable": True,
                }

        return {
            "name": fn.name,
            "symbol": fn.name,
            "line": fn.line,
            "extern_c": fn.extern_abi == "C",
            "preserves_all": bool(fn.calling and fn.calling.preserves_all),
            "has_return": fn.ret is not None,
            "hl_params": hl_params,
            "param_storage": {
                p.name: (True if p.storage.target is None else frozenset({p.storage.target}))
                for p in fn.params if p.storage is not None
            },
            "params_text": ", ".join(f"{n}: {k}" for n, k in hl_params),
            "ocl_params_text": ", ".join(ocl_params),
            "ocl_ret": ocl_ret,
            "ocl_clauses": ocl_clauses,
            "explicit_stack": explicit_stack,
            "stack_budget": stack_budget,
            "base_needs": base_needs,
            "writable_bufs": writable_bufs,
            "src": self.src,
            "impls": impls,
        }

    def lower(self):
        const_ocl = [f"const {nm}: u64 = {val}" for nm, val in self.tm.consts.items()]
        spec_ocl = [self._format_spec_fn(sf) for sf in self.tm.spec_order]
        fn_recs = [self._lower_fn_record(fn) for fn in self.tm.fn_order]
        rd_ocl = self._emit_rd_helpers()
        return {
            "uses": [(u.alias, u.target, u.line) for u in self.tm.file_ast.uses],
            "consts": dict(self.tm.consts),
            "ocl_decls": const_ocl + rd_ocl + spec_ocl + self.extra_spec_fns,
            "fns": fn_recs,
            "mod_maps": self.tm.mod_maps,
        }


def lower_ode2_source(text, src="<ode>"):
    """Full pure Ode 2.0 front end: parse -> stage -> typecheck -> direct `hl_ast` IR + Ode 2.0 `.ocl`."""
    from ode2_parse import parse_ode2
    from ode2_proto import stage_file
    from ode2_type import check_module
    ast = parse_ode2(text, src=src)
    staged, mod_maps = stage_file(ast)
    tm = check_module(staged, mod_maps=mod_maps)
    return DirectLowerer(tm).lower()
