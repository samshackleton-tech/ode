#!/usr/bin/env python3
"""Deterministic 1-to-1 lowering of typed Ode 2.0 modules (`TypedModule`) into
verifier-ready Ode source + canonical contracts.

Lowers:
  - Typed `spec fn` -> `def` (with Option 2B `+%`/`-%`/`*%`, `le_bytes(eb, ...)` for strided
    `[u16|u32|u64; N]`, and little-endian field reads on `&Struct`).
  - Refinements (`u8..u64`, `u64<lo..hi>`, `u8<1..=11>`, `{ x: T | P }`, `Fe[B]`, `&mut T ~> U`)
    -> exact `requires` / `ensures` / `returns ... below N`.
  - Capabilities (`&[T]` -> `(ptr, len)`, `&[T; N]` / `&out [T; N]` / `&mut [T; N]`, `&Struct`)
    -> disjointness clauses + fixed/dynamic byte runs (1 register for `&Struct`!).
  - Local `[Struct; N]` -> Structure-of-Arrays (SoA) uniform strided stack buffers.
  - `frame` / `frame(x86_64)` / `frame(arm64)` typed stack structs -> `stack var` on the target
    architecture (0 GPRs on x86_64) and GPR `var` on the other target, completely stripped from
    `.ocl` so cross-target contract IDs stay identical.
  - `invariant out[0..i] == [...]` -> `writes out[.. i] = ...`; other `invariant`s -> `maintains`.
  - Contract-boundary `trace T` + `reveal expr` -> `trace depends on ...`.
  - Post-ABI `calling { preserves_all }` -> verified manifest preserving all non-return GPRs.
"""
from ode2_parse import (
    ConstDecl, StructDecl, SpecFnDecl, FnDecl,
    TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType,
    Block, LetStmt, VarStmt, AssignStmt, ExprStmt, IfStmt, ForStmt, WhileStmt, UnrollStmt,
    JoinStmt, BreakStmt, ContinueStmt, ReturnStmt, DropStmt, TargetBlockStmt, AsmBlockStmt,
    IntLit, BoolLit, StrLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr,
    FieldExpr, IfExpr, CompExpr, ListExpr, StructLitExpr, RefExpr, OldExpr,
)
from ode2_proto import eval_const_int
from ode2_type import INT_BITS, INT_BYTES, type_byte_size, _base_struct_name, _is_trace_type, _subst_idx_type


class Ode2LowerErr(Exception):
    """Lowering error translating typed Ode 2.0 into verifier-ready Ode code."""


class Lowerer:
    def __init__(self, tm):
        self.tm = tm
        self.src = tm.file_ast.src
        self.extra_defs = []         # synthesized helper defs (struct field readers, comp defs)
        self._rd_helpers = set()     # widths in {2, 4, 8} needing `__ode2_rd_u{16,32,64}`
        self._comp_seq = 0
        self._fn_out_comp_defs = {}  # (fn_name, out_name) -> (def_name, call_args_str, elem_bytes, hi_const)

    # --- Helpers for byte-backed struct field reads in specs ---

    def _need_rd_helper(self, eb):
        if eb in (2, 4, 8):
            self._rd_helpers.add(eb)
        return {1: None, 2: "__ode2_rd_u16", 4: "__ode2_rd_u32", 8: "__ode2_rd_u64"}[eb]

    def _spec_read_field(self, base_s, fl):
        if fl.elem_bytes == 1:
            return f"{base_s}[{fl.offset}]"
        h = self._need_rd_helper(fl.elem_bytes)
        return f"{h}({base_s}, {fl.offset})"

    def _emit_rd_helpers(self):
        out = []
        if 2 in self._rd_helpers:
            out.append("def __ode2_rd_u16(b, o) { b[o] + 256 * b[o + 1] }")
        if 4 in self._rd_helpers:
            out.append("def __ode2_rd_u32(b, o) { b[o] + 256 * b[o + 1] + 65536 * b[o + 2] + 16777216 * b[o + 3] }")
        if 8 in self._rd_helpers:
            out.append(
                "def __ode2_rd_u64(b, o) { "
                "b[o] + 256 * b[o + 1] + 65536 * b[o + 2] + 16777216 * b[o + 3] + "
                "4294967296 * b[o + 4] + 1099511627776 * b[o + 5] + "
                "281474976710656 * b[o + 6] + 72057594037927936 * b[o + 7] }"
            )
        return out

    # --- Spec Expression Emitter (Option 2B + `le_bytes` + struct projections) ---

    def _type_width_bits(self, ty):
        if ty is None:
            return 64
        b = ty.base if isinstance(ty, TypeRef) else ty
        if isinstance(b, PredType):
            b = b.base
        if isinstance(b, IntType):
            return INT_BITS[b.name]
        return 64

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

    def _spec_expr(self, expr, env_types, width_bits=64, slice_len_map=None):
        """Translate an Ode 2.0 specification expression into Ode canonical spec syntax."""
        slice_len_map = slice_len_map or {}
        if expr is None:
            return "0"
        if isinstance(expr, IntLit):
            return str(expr.value)
        if isinstance(expr, BoolLit):
            return "1" if expr.value else "0"
        if isinstance(expr, IdentExpr):
            return expr.name
        if isinstance(expr, OldExpr):
            # In `.ocl`, an `ensures` RHS evaluates every buffer/var at function entry!
            return self._spec_expr(expr.expr, env_types, width_bits, slice_len_map)
        if isinstance(expr, UnaryExpr):
            sub = self._spec_expr(expr.expr, env_types, width_bits, slice_len_map)
            if expr.op == "!":
                return f"(if {sub} == 0 then 1 else 0)"
            if expr.op == "-":
                return f"(0 - {sub})"
            if expr.op == "~":
                mask = (1 << width_bits) - 1
                return f"({mask} ^ {sub})"
            return f"({expr.op}{sub})"
        if isinstance(expr, BinExpr):
            op = expr.op
            l = self._spec_expr(expr.lhs, env_types, width_bits, slice_len_map)
            r = self._spec_expr(expr.rhs, env_types, width_bits, slice_len_map)
            mod = 1 << width_bits
            if op == "+%":
                return f"(({l} + {r}) % {mod})"
            if op == "-%":
                return f"((({l} + {mod}) - {r}) % {mod})"
            if op == "*%":
                if width_bits == 64:
                    return f"({l} *% {r})"
                return f"(({l} * {r}) % {mod})"
            if op == ">>":
                k = eval_const_int(expr.rhs, self.tm.consts, self.src)
                if k is not None and 0 <= k <= 64:
                    return f"({l} / {1 << k})"
                return f"({l} >> {r})"
            if op == "<<":
                k = eval_const_int(expr.rhs, self.tm.consts, self.src)
                if k is not None and 0 <= k <= 64:
                    return f"({l} * {1 << k})"
                return f"({l} << {r})"
            if op == "&&":
                return f"(if {l} != 0 then (if {r} != 0 then 1 else 0) else 0)"
            if op == "||":
                return f"(if {l} != 0 then 1 else (if {r} != 0 then 1 else 0))"
            return f"({l} {op} {r})"
        if isinstance(expr, FieldExpr):
            if expr.field == "len":
                if isinstance(expr.base, IdentExpr) and expr.base.name in slice_len_map:
                    return slice_len_map[expr.base.name]
                if isinstance(expr.base, IdentExpr) and expr.base.name in env_types:
                    bt = env_types[expr.base.name]
                    ib = bt.base.inner.base if isinstance(bt.base, RefType) else bt.base
                    if isinstance(ib, ArrayType):
                        n = eval_const_int(ib.length, self.tm.consts, self.src)
                        if n is not None:
                            return str(n)
                base_s = self._spec_expr(expr.base, env_types, width_bits, slice_len_map)
                return f"len({base_s})"
            # Module/alias reference `alias.sym`
            if isinstance(expr.base, IdentExpr) and expr.base.name in self.tm.use_aliases:
                return f"{expr.base.name}.{expr.field}"
            # Struct field projection on byte-backed `&Struct`
            if isinstance(expr.base, IdentExpr) and expr.base.name in env_types:
                sn = _base_struct_name(env_types[expr.base.name])
                if sn and sn in self.tm.structs and expr.field in self.tm.structs[sn].field_map:
                    fl = self.tm.structs[sn].field_map[expr.field]
                    return self._spec_read_field(expr.base.name, fl)
            if isinstance(expr.base, OldExpr) and isinstance(expr.base.expr, IdentExpr) and expr.base.expr.name in env_types:
                sn = _base_struct_name(env_types[expr.base.expr.name])
                if sn and sn in self.tm.structs and expr.field in self.tm.structs[sn].field_map:
                    fl = self.tm.structs[sn].field_map[expr.field]
                    return self._spec_read_field(expr.base.expr.name, fl)
            return f"{self._spec_expr(expr.base, env_types, width_bits, slice_len_map)}.{expr.field}"
        if isinstance(expr, IndexExpr):
            bs = self._spec_expr(expr.base, env_types, width_bits, slice_len_map)
            ix = self._spec_expr(expr.idx, env_types, width_bits, slice_len_map)
            if isinstance(expr.base, IdentExpr) and expr.base.name in env_types:
                eb = self._array_elem_bytes(env_types[expr.base.name])
                if eb > 1:
                    h = self._need_rd_helper(eb)
                    return f"{h}({bs}, ({ix}) * {eb})"
            return f"{bs}[{ix}]"
        if isinstance(expr, SliceExpr):
            bs = self._spec_expr(expr.base, env_types, width_bits, slice_len_map)
            lo = self._spec_expr(expr.lo, env_types, width_bits, slice_len_map) if expr.lo else "0"
            hi = self._spec_expr(expr.hi, env_types, width_bits, slice_len_map) if expr.hi else f"len({bs})"
            return f"{bs}[{lo}..{hi}]"
        if isinstance(expr, CallExpr):
            if isinstance(expr.callee, IdentExpr):
                nm = expr.callee.name
                if nm in INT_BITS:
                    w = INT_BITS[nm]
                    a0 = self._spec_expr(expr.args[0], env_types, width_bits, slice_len_map)
                    return f"({a0} % {1 << w})" if w < 64 else a0
                if nm == "select" and len(expr.args) == 3:
                    c = self._spec_expr(expr.args[0], env_types, width_bits, slice_len_map)
                    t = self._spec_expr(expr.args[1], env_types, width_bits, slice_len_map)
                    f = self._spec_expr(expr.args[2], env_types, width_bits, slice_len_map)
                    return f"(if {c} then {t} else {f})"
            cs = self._spec_expr(expr.callee, env_types, width_bits, slice_len_map)
            args = [self._spec_expr(a, env_types, width_bits, slice_len_map) for a in expr.args]
            return f"{cs}({', '.join(args)})"
        if isinstance(expr, IfExpr):
            c = self._spec_expr(expr.cond, env_types, width_bits, slice_len_map)
            t = self._spec_block(expr.then_blk, env_types, width_bits, slice_len_map)
            e = (self._spec_expr(expr.else_blk, env_types, width_bits, slice_len_map)
                 if isinstance(expr.else_blk, IfExpr)
                 else self._spec_block(expr.else_blk, env_types, width_bits, slice_len_map))
            return f"(if {c} then {t} else {e})"
        if isinstance(expr, CompExpr):
            sub_env = dict(env_types)
            sub_env[expr.var] = TypeRef(base=IntType("u64", expr.line), line=expr.line)
            b = self._spec_expr(expr.body, sub_env, width_bits, slice_len_map)
            lo = self._spec_expr(expr.lo, env_types, width_bits, slice_len_map)
            hi = self._spec_expr(expr.hi, env_types, width_bits, slice_len_map)
            return f"[{b} for {expr.var} in {lo}..{hi}]"
        if isinstance(expr, ListExpr):
            els = [self._spec_expr(e, env_types, width_bits, slice_len_map) for e in expr.elems]
            return "[" + ", ".join(els) + "]"
        if isinstance(expr, RefExpr):
            return self._spec_expr(expr.expr, env_types, width_bits, slice_len_map)
        raise Ode2LowerErr(f"{self.src}: line {getattr(expr, 'line', 1)}: unsupported spec expression `{expr}`")

    def _spec_block(self, blk, env_types, width_bits=64, slice_len_map=None):
        cur_env = dict(env_types)
        lets = []
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                ew = self._type_width_bits(st.ty) if st.ty else width_bits
                val = self._spec_expr(st.expr, cur_env, ew, slice_len_map)
                lets.append(f"let {st.name} = {val}")
                if st.ty:
                    cur_env[st.name] = st.ty
            elif isinstance(st, ExprStmt) and blk.tail_expr is None:
                return self._spec_expr(st.expr, cur_env, width_bits, slice_len_map)
        tail = self._spec_expr(blk.tail_expr, cur_env, width_bits, slice_len_map)
        if not lets:
            return tail
        return "{ " + "; ".join(lets) + "; " + tail + " }"

    def _fn_is_word_mode(self, fn):
        """True iff `fn` uses `&mut [u32; N]` in-place word runs or SIMD `u32x4`/`u32x16` types."""
        for p in fn.params:
            b = p.ty.base
            if isinstance(b, RefType) and b.mode == "mut" and isinstance(b.inner.base, ArrayType):
                eb = b.inner.base.elem.base
                if isinstance(eb, IntType) and eb.name == "u32":
                    return True
        for lt in self.tm.fn_local_types.get(fn.name, {}).values():
            if lt and isinstance(lt.base, PrimType) and lt.base.name in ("u32x4", "u32x16"):
                return True
        return False

    def _lower_spec_fn(self, sf, word_mode=False):
        env_types = {p.name: p.ty for p in sf.params}
        wbits = self._type_width_bits(sf.ret_ty)
        eb = self._array_elem_bytes(sf.ret_ty)
        if eb > 1 and isinstance(sf.ret_ty.base, ArrayType):
            wbits = eb * 8
        if word_mode:
            body_s = self._spec_block_word(sf.body, env_types)
        else:
            body_s = self._spec_block(sf.body, env_types, width_bits=wbits, slice_len_map={})
            if eb > 1 and isinstance(sf.ret_ty.base, ArrayType):
                body_s = f"le_bytes({eb}, {body_s})"
        pnames = ", ".join(p.name for p in sf.params)
        return f"def {sf.name}({pnames}) {{ {body_s} }}"

    def _spec_expr_word(self, expr, env_types):
        """Translate a word-mode (`[u32; N]`) specification expression (where `a[i]` is a 32-bit word)."""
        if expr is None: return "0"
        if isinstance(expr, IntLit): return f"word({expr.value})"
        if isinstance(expr, IdentExpr): return expr.name
        if isinstance(expr, OldExpr): return self._spec_expr_word(expr.expr, env_types)
        if isinstance(expr, IndexExpr):
            return f"{self._spec_expr_word(expr.base, env_types)}[{self._spec_expr(expr.idx, env_types, 64, {})}]"
        if isinstance(expr, BinExpr):
            op = "+" if expr.op == "+%" else ("-" if expr.op == "-%" else expr.op)
            return f"({self._spec_expr_word(expr.lhs, env_types)} {op} {self._spec_expr_word(expr.rhs, env_types)})"
        if isinstance(expr, CallExpr):
            if isinstance(expr.callee, IdentExpr) and expr.callee.name in ("rotr", "rotl"):
                a0 = self._spec_expr_word(expr.args[0], env_types)
                a1 = self._spec_expr(expr.args[1], env_types, 64, {})
                return f"({a0} >>> {a1})" if expr.callee.name == "rotr" else f"({a0} <<< {a1})"
            cs = self._spec_expr(expr.callee, env_types, 64, {})
            args = [self._spec_expr_word(a, env_types) for a in expr.args]
            return f"{cs}({', '.join(args)})"
        if isinstance(expr, ListExpr):
            return "[" + ", ".join(self._spec_expr_word(e, env_types) for e in expr.elems) + "]"
        if isinstance(expr, CompExpr):
            sub_env = dict(env_types)
            sub_env[expr.var] = TypeRef(base=IntType("u64", expr.line), line=expr.line)
            b = self._spec_expr_word(expr.body, sub_env)
            lo = self._spec_expr(expr.lo, env_types, 64, {})
            hi = self._spec_expr(expr.hi, env_types, 64, {})
            return f"[{b} for {expr.var} in {lo}..{hi}]"
        return self._spec_expr(expr, env_types, 32, {})

    def _spec_block_word(self, blk, env_types):
        lets = []
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                lets.append(f"let {st.name} = {self._spec_expr_word(st.expr, env_types)}")
        tail = self._spec_expr_word(blk.tail_expr, env_types)
        return tail if not lets else ("{ " + "; ".join(lets) + "; " + tail + " }")


    # --- Function Header & Contract Lowering ---

    def _free_spec_vars(self, expr, bound):
        out = []
        def walk(e, b):
            if e is None:
                return
            if isinstance(e, IdentExpr):
                if e.name not in b and e.name not in self.tm.consts and e.name not in self.tm.spec_fns and e.name not in self.tm.use_aliases and e.name not in out:
                    out.append(e.name)
            elif isinstance(e, BinExpr):
                walk(e.lhs, b); walk(e.rhs, b)
            elif isinstance(e, UnaryExpr):
                walk(e.expr, b)
            elif isinstance(e, CallExpr):
                walk(e.callee, b)
                for a in e.args:
                    walk(a, b)
            elif isinstance(e, IndexExpr):
                walk(e.base, b); walk(e.idx, b)
            elif isinstance(e, SliceExpr):
                walk(e.base, b); walk(e.lo, b); walk(e.hi, b)
            elif isinstance(e, FieldExpr):
                if e.field != "len" or not isinstance(e.base, IdentExpr):
                    walk(e.base, b)
                else:
                    walk(e.base, b)
            elif isinstance(e, IfExpr):
                walk(e.cond, b)
                for st in e.then_blk.stmts:
                    if isinstance(st, LetStmt):
                        walk(st.expr, b); b = b | {st.name}
                walk(e.then_blk.tail_expr, b)
                if isinstance(e.else_blk, IfExpr):
                    walk(e.else_blk, b)
                else:
                    for st in e.else_blk.stmts:
                        if isinstance(st, LetStmt):
                            walk(st.expr, b); b = b | {st.name}
                    walk(e.else_blk.tail_expr, b)
            elif isinstance(e, CompExpr):
                walk(e.lo, b); walk(e.hi, b); walk(e.body, b | {e.var})
            elif isinstance(e, ListExpr):
                for x in e.elems:
                    walk(x, b)
            elif isinstance(e, OldExpr):
                walk(e.expr, b)
        walk(expr, set(bound))
        return out

    def _emit_scalar_refinement_requires(self, var_s, ty, reqs):
        b = ty.base if isinstance(ty, TypeRef) else ty
        if isinstance(b, PredType):
            self._emit_scalar_refinement_requires(var_s, b.base, reqs)
            p_s = self._spec_expr(b.pred, {}, 64, {})
            if b.var != var_s:
                import re
                p_s = re.sub(rf"\b{re.escape(b.var)}\b", var_s, p_s)
            reqs.append(f"requires {p_s}")
            return
        if isinstance(b, PrimType) and b.name == "bool":
            reqs.append(f"requires {var_s} < 2")
            return
        if isinstance(b, IntType):
            bits = INT_BITS[b.name]
            if bits < 64 and b.hi is None:
                reqs.append(f"requires {var_s} < {1 << bits}")
            if b.lo is not None:
                lo_s = self._spec_expr(b.lo, {}, 64, {})
                if lo_s != "0":
                    reqs.append(f"requires {var_s} >= {lo_s}")
            if b.hi is not None:
                hi_s = self._spec_expr(b.hi, {}, 64, {})
                op = "<=" if b.inclusive else "<"
                reqs.append(f"requires {var_s} {op} {hi_s}")

    def _ret_below_bound(self, ret_spec):
        if ret_spec is None:
            return None
        b = ret_spec.ty.base
        if isinstance(b, PredType):
            b = b.base
        if isinstance(b, PrimType) and b.name == "bool":
            return 2
        if isinstance(b, IntType):
            if b.hi is not None:
                v = eval_const_int(b.hi, self.tm.consts, self.src)
                if v is not None:
                    return v + 1 if b.inclusive else v
            if INT_BITS[b.name] < 64:
                return 1 << INT_BITS[b.name]
        return None

    def _emit_struct_param_requires(self, pname, nty, reqs):
        if nty.name not in self.tm.structs:
            return
        sl = self.tm.structs[nty.name]
        idx_env = {ip.name: arg for ip, arg in zip(sl.idx_params, nty.idx_args)}
        for fl in sl.fields:
            fty = _subst_idx_type(fl.ty, idx_env)
            val_s = self._spec_read_field(pname, fl)
            self._emit_scalar_refinement_requires(val_s, fty, reqs)

    def _lower_fn_header(self, fn):
        """Return `(params_str, clauses_lines, slice_len_map, env_types, out_caps, mut_caps, has_preserves_all)`."""
        params_out = []
        reqs = []
        ensures = []
        returns_clause = None
        decreases_clause = None
        stack_clause = None
        needs_clauses = []
        reveal_exprs = []
        slice_len_map = {}   # slice_param -> len_param_name
        env_types = {p.name: p.ty for p in fn.params}
        ref_params = []      # [(name, mode, elem_bytes, total_bytes_or_None)]
        out_caps = set()
        mut_caps = set()
        ret_var = fn.ret.name if (fn.ret and fn.ret.name) else "result"
        ret_wbits = self._type_width_bits(fn.ret.ty) if fn.ret else 64

        word_mode = self._fn_is_word_mode(fn)
        for p in fn.params:
            b = p.ty.base
            if isinstance(b, RefType):
                ib = b.inner.base
                if isinstance(ib, SliceType):
                    ln_nm = f"{p.name}_len"
                    slice_len_map[p.name] = ln_nm
                    params_out.append(f"{p.name}: {ln_nm} bytes")
                    params_out.append(f"{ln_nm}: u64")
                    ref_params.append((p.name, b.mode, self._array_elem_bytes(b.inner), None))
                elif isinstance(ib, ArrayType):
                    n_elems = eval_const_int(ib.length, self.tm.consts, self.src)
                    if word_mode and isinstance(ib.elem.base, IntType) and ib.elem.base.name == "u32" and n_elems is not None:
                        params_out.append(f"{p.name}: {n_elems} u32")
                        ref_params.append((p.name, b.mode, 4, n_elems * 4))
                    else:
                        nbytes, al, eb = type_byte_size(b.inner, self.tm.structs, self.tm.consts, self.src)
                        params_out.append(f"{p.name}: {nbytes} bytes")
                        if p.ty.align > 1 or b.inner.align > 1:
                            reqs.append(f"requires aligned({p.name}, {max(p.ty.align, b.inner.align)})")
                        ref_params.append((p.name, b.mode, eb, nbytes))
                elif isinstance(ib, NamedType) and ib.name in self.tm.structs:
                    sl = self.tm.structs[ib.name]
                    params_out.append(f"{p.name}: {sl.total_bytes} bytes")
                    if p.ty.align > 1 or sl.align > 1:
                        reqs.append(f"requires aligned({p.name}, {max(p.ty.align, sl.align)})")
                    ref_params.append((p.name, b.mode, sl.align, sl.total_bytes))
                else:
                    nbytes, al, eb = type_byte_size(b.inner, self.tm.structs, self.tm.consts, self.src)
                    params_out.append(f"{p.name}: {nbytes} bytes")
                    ref_params.append((p.name, b.mode, eb, nbytes))
                if b.mode == "out":
                    out_caps.add(p.name)
                elif b.mode == "mut":
                    mut_caps.add(p.name)
            else:
                # Scalar parameter
                if isinstance(b, PrimType) and b.name in ("u32x4", "u32x16"):
                    params_out.append(f"{p.name}: {b.name}")
                else:
                    params_out.append(f"{p.name}: u64")
                    self._emit_scalar_refinement_requires(p.name, p.ty, reqs)

        # Capability exclusivity -> automatic disjointness clauses
        for i in range(len(ref_params)):
            nm_i, mode_i, _, _ = ref_params[i]
            for j in range(i + 1, len(ref_params)):
                nm_j, mode_j, _, _ = ref_params[j]
                if mode_i in ("out", "mut") or mode_j in ("out", "mut"):
                    reqs.append(f"requires disjoint({nm_i}, {nm_j}, 1)")

        # Lower explicit contract clauses
        for cl in fn.contracts:
            if cl.kind == "requires":
                for e in cl.items:
                    reqs.append(f"requires {self._spec_expr(e, env_types, 64, slice_len_map)}")
            elif cl.kind == "decreases":
                decreases_clause = f"decreases {self._spec_expr(cl.items[0], env_types, 64, slice_len_map)}"
            elif cl.kind == "stack":
                stack_clause = f"stack {self._spec_expr(cl.items[0], env_types, 64, slice_len_map)}"
            elif cl.kind == "needs":
                for feat in cl.items:
                    needs_clauses.append(f"needs {feat}")
            elif cl.kind == "reveal":
                for e in cl.items:
                    reveal_exprs.append(self._spec_expr(e, env_types, 64, slice_len_map))
            elif cl.kind == "ensures":
                for e in cl.items:
                    if isinstance(e, BinExpr) and e.op == "==" and isinstance(e.lhs, IdentExpr):
                        lname = e.lhs.name
                        if lname == ret_var and fn.ret is not None:
                            rhs_s = self._spec_expr(e.rhs, env_types, ret_wbits, slice_len_map)
                            rb = self._ret_below_bound(fn.ret)
                            returns_clause = f"returns {rhs_s} below {rb}" if rb is not None else f"returns {rhs_s}"
                            continue
                        if lname in out_caps or lname in mut_caps:
                            eb = self._array_elem_bytes(env_types[lname])
                            rhs_e = e.rhs
                            if word_mode and eb == 4:
                                rhs_s = self._spec_expr_word(rhs_e, env_types)
                                ensures.append(f"ensures {lname} = {rhs_s}")
                            elif isinstance(rhs_e, CompExpr):
                                # Synthesize an `each` (or `le_bytes(eb, each)`) def so `Core.lean`
                                # matches loop `writes out[.. i] = def(...)` identically!
                                self._comp_seq += 1
                                dname = f"__ode2_seq_{fn.name}_{lname}_{self._comp_seq}"
                                free_vs = [v for v in self._free_spec_vars(rhs_e, {rhs_e.var}) if v in env_types or v in slice_len_map.values()]
                                # Map slice param names directly (keep spec param names)
                                body_wbits = eb * 8 if eb > 1 else 64
                                comp_s = self._spec_expr(rhs_e, env_types, body_wbits, {})
                                def_body = f"le_bytes({eb}, {comp_s})" if eb > 1 else comp_s
                                self.extra_defs.append(f"def {dname}({', '.join(free_vs)}) {{ {def_body} }}")
                                call_args = ", ".join(free_vs)
                                hi_c = eval_const_int(rhs_e.hi, self.tm.consts, self.src)
                                self._fn_out_comp_defs[(fn.name, lname)] = (dname, call_args, eb, hi_c)
                                ensures.append(f"ensures {lname} = {dname}({call_args})")
                            else:
                                rhs_s = self._spec_expr(rhs_e, env_types, eb * 8 if eb > 1 else 64, {})
                                ensures.append(f"ensures {lname} = {rhs_s}")
                            continue
                    # Struct field / general ensures fallback: if `ensures s.f == expr` for `&out`/`&mut` struct
                    if isinstance(e, BinExpr) and e.op == "==" and isinstance(e.lhs, FieldExpr) and isinstance(e.lhs.base, IdentExpr):
                        sname = e.lhs.base.name
                        if sname in out_caps or sname in mut_caps:
                            # Collected below if all fields of struct are specified
                            ensures.append(("__struct_field__", sname, e.lhs.field, e.rhs))
                            continue
                    # General boolean ensures on return value or side condition
                    ensures.append(f"ensures {self._spec_expr(e, env_types, 64, slice_len_map)}")

        # Merge per-field struct ensures (`ensures out.l0 == e0, out.l1 == e1, ...`) into one `ensures out = le_bytes(...)`!
        final_ensures = []
        sf_groups = {}
        for item in ensures:
            if isinstance(item, tuple) and item[0] == "__struct_field__":
                _, sname, fname, rhs_e = item
                sf_groups.setdefault(sname, {})[fname] = rhs_e
            else:
                final_ensures.append(item)
        for sname, fmap in sf_groups.items():
            sn = _base_struct_name(env_types[sname])
            if sn and sn in self.tm.structs:
                sl = self.tm.structs[sn]
                widths = {fl.elem_bytes for fl in sl.fields}
                if len(widths) == 1 and all(fl.name in fmap for fl in sl.fields):
                    eb = next(iter(widths))
                    self._comp_seq += 1
                    dname = f"__ode2_struct_{fn.name}_{sname}_{self._comp_seq}"
                    # Build a comprehension over `0..len(fields)` using nested `if i == k then expr_k`
                    # so `Core.lean` handles uniform strided struct outputs cleanly!
                    free_vs = []
                    exprs_s = []
                    for fl in sl.fields:
                        re_e = fmap[fl.name]
                        for v in self._free_spec_vars(re_e, set()):
                            if v in env_types and v not in free_vs:
                                free_vs.append(v)
                        exprs_s.append(self._spec_expr(re_e, env_types, eb * 8, {}))
                    chain = exprs_s[-1]
                    for k in range(len(exprs_s) - 2, -1, -1):
                        chain = f"(if __i == {k} then {exprs_s[k]} else {chain})"
                    def_body = f"le_bytes({eb}, [{chain} for __i in 0..{len(exprs_s)}])" if eb > 1 else f"[{chain} for __i in 0..{len(exprs_s)}]"
                    self.extra_defs.append(f"def {dname}({', '.join(free_vs)}) {{ {def_body} }}")
                    final_ensures.append(f"ensures {sname} = {dname}({', '.join(free_vs)})")

        # Trace clause from `trace T` params + slice lengths + `reveal` expressions
        trace_items = list(dict.fromkeys(self.tm.fn_trace_params.get(fn.name, []) + reveal_exprs))
        clauses = []
        clauses.extend(reqs)
        if decreases_clause:
            clauses.append(decreases_clause)
        if returns_clause:
            clauses.append(returns_clause)
        clauses.extend(final_ensures)
        if trace_items:
            clauses.append(f"trace depends on {', '.join(trace_items)}")
        if stack_clause:
            clauses.append(stack_clause)
        clauses.extend(needs_clauses)

        has_pres_all = bool(fn.calling and fn.calling.preserves_all)
        return ", ".join(params_out), clauses, slice_len_map, env_types, out_caps, mut_caps, has_pres_all


    # --- Body & Statement Lowering (1-to-1 Deterministic) ---

    def _has_target_specific(self, fn):
        """Return True iff `fn` uses `frame(x86_64)` / `frame(arm64)` or `for x86_64/arm64` blocks."""
        for _, (st_spec, _) in self.tm.fn_frame_vars.get(fn.name, {}).items():
            if st_spec.target is not None:
                return True
        def walk(blk):
            for st in blk.stmts:
                if isinstance(st, (TargetBlockStmt, AsmBlockStmt)):
                    return True
                if isinstance(st, IfStmt):
                    if walk(st.then_blk): return True
                    if isinstance(st.else_blk, IfStmt) and walk(Block([st.else_blk])): return True
                    if isinstance(st.else_blk, Block) and walk(st.else_blk): return True
                elif isinstance(st, (ForStmt, WhileStmt, UnrollStmt)):
                    if walk(st.body): return True
                elif isinstance(st, Block) and walk(st):
                    return True
            return False
        return walk(fn.body)

    def _is_frame_on(self, storage, arch):
        if storage is None:
            return False
        return storage.target is None or storage.target == arch

    def _collect_addr_taken_locals(self, blk):
        taken = set()
        def walk_e(e):
            if e is None: return
            if isinstance(e, RefExpr):
                r = e.expr
                while isinstance(r, (FieldExpr, IndexExpr, SliceExpr)):
                    r = r.base
                if isinstance(r, IdentExpr):
                    taken.add(r.name)
            elif isinstance(e, CallExpr):
                for a in e.args: walk_e(a)
            elif isinstance(e, BinExpr):
                walk_e(e.lhs); walk_e(e.rhs)
            elif isinstance(e, UnaryExpr):
                walk_e(e.expr)
        def walk_b(b):
            for st in b.stmts:
                if isinstance(st, LetStmt): walk_e(st.expr)
                elif isinstance(st, VarStmt): walk_e(st.init)
                elif isinstance(st, AssignStmt): walk_e(st.target); walk_e(st.expr)
                elif isinstance(st, ExprStmt): walk_e(st.expr)
                elif isinstance(st, ReturnStmt): walk_e(st.expr)
                elif isinstance(st, IfStmt):
                    walk_e(st.cond); walk_b(st.then_blk)
                    if isinstance(st.else_blk, IfStmt): walk_b(Block([st.else_blk]))
                    elif isinstance(st.else_blk, Block): walk_b(st.else_blk)
                elif isinstance(st, (ForStmt, WhileStmt, UnrollStmt, TargetBlockStmt)): walk_b(st.body)
                elif isinstance(st, Block): walk_b(st)
        walk_b(blk)
        return taken

    def _hl_type_str(self, ty):
        if ty is None:
            return "u64"
        b = ty.base if isinstance(ty, TypeRef) else ty
        if isinstance(b, PredType):
            b = b.base
        if isinstance(b, PrimType) and b.name in ("u32x4", "u32x16"):
            return b.name
        return "u64"

    def _lower_expr(self, expr, ctx):
        """Lower a runtime Ode 2.0 expression to High-Level Ode expression string."""
        if expr is None:
            return "0"
        if isinstance(expr, IntLit):
            return str(expr.value)
        if isinstance(expr, BoolLit):
            return "1" if expr.value else "0"
        if isinstance(expr, IdentExpr):
            return expr.name
        if isinstance(expr, UnaryExpr):
            sub = self._lower_expr(expr.expr, ctx)
            if expr.op == "!":
                return f"({sub} == 0)"
            if expr.op == "~":
                return f"({sub} ^ 0xffffffffffffffff)"
            return f"({expr.op}{sub})"
        if isinstance(expr, BinExpr):
            l = self._lower_expr(expr.lhs, ctx)
            r = self._lower_expr(expr.rhs, ctx)
            return f"({l} {expr.op} {r})"
        if isinstance(expr, FieldExpr):
            if expr.field == "len":
                if isinstance(expr.base, IdentExpr) and expr.base.name in ctx["slice_len_map"]:
                    return ctx["slice_len_map"][expr.base.name]
                if isinstance(expr.base, IdentExpr) and expr.base.name in ctx["env_types"]:
                    bt = ctx["env_types"][expr.base.name]
                    ib = bt.base.inner.base if isinstance(bt.base, RefType) else bt.base
                    if isinstance(ib, ArrayType):
                        n = eval_const_int(ib.length, self.tm.consts, self.src)
                        if n is not None:
                            return str(n)
            # SoA array element field access: `ranks[idx].sym_off` -> uniform strided array load!
            if isinstance(expr.base, IndexExpr) and isinstance(expr.base.base, IdentExpr):
                anm = expr.base.base.name
                if anm in ctx["soa_arrays"]:
                    sl, _ = ctx["soa_arrays"][anm]
                    fl = sl.field_map[expr.field]
                    idx_s = self._lower_expr(expr.base.idx, ctx)
                    bname = f"{anm}__{fl.name}"
                    return self._emit_strided_load(bname, idx_s, fl.elem_bytes)
            # Local scalar-flattened struct (`st.v0` -> `st__v0`)
            if isinstance(expr.base, IdentExpr) and expr.base.name in ctx["flat_structs"]:
                return f"{expr.base.name}__{expr.field}"
            # Byte-backed struct capability (`a.l0` -> `a.u64(0)`, `a.u32(off)`, etc.)
            if isinstance(expr.base, IdentExpr) and expr.base.name in ctx["env_types"]:
                sn = _base_struct_name(ctx["env_types"][expr.base.name])
                if sn and sn in self.tm.structs and expr.field in self.tm.structs[sn].field_map:
                    fl = self.tm.structs[sn].field_map[expr.field]
                    return self._emit_off_load(expr.base.name, str(fl.offset), fl.elem_bytes)
            # Module/use alias call target `alias.fn`
            if isinstance(expr.base, IdentExpr) and expr.base.name in self.tm.use_aliases:
                return f"{expr.base.name}.{expr.field}"
            return f"{self._lower_expr(expr.base, ctx)}.{expr.field}"
        if isinstance(expr, IndexExpr):
            bs = self._lower_expr(expr.base, ctx)
            ix = self._lower_expr(expr.idx, ctx)
            if isinstance(expr.base, IdentExpr) and expr.base.name in ctx["env_types"]:
                eb = self._array_elem_bytes(ctx["env_types"][expr.base.name])
                return self._emit_strided_load(bs, ix, eb)
            return f"{bs}[{ix}]"
        if isinstance(expr, RefExpr):
            return self._lower_expr(expr.expr, ctx)
        if isinstance(expr, CallExpr):
            if isinstance(expr.callee, IdentExpr):
                nm = expr.callee.name
                if nm == "u8" and len(expr.args) == 1:
                    return f"({self._lower_expr(expr.args[0], ctx)} & 0xff)"
                if nm == "u16" and len(expr.args) == 1:
                    return f"({self._lower_expr(expr.args[0], ctx)} & 0xffff)"
                if nm == "u32" and len(expr.args) == 1:
                    return f"({self._lower_expr(expr.args[0], ctx)} & 0xffffffff)"
                if nm == "u64" and len(expr.args) == 1:
                    return self._lower_expr(expr.args[0], ctx)
            cs = self._lower_expr(expr.callee, ctx)
            # Expand slice arguments `&slice` into `(ptr, len)` matching the callee's `(a, a_len)` signature!
            call_args = []
            for a in expr.args:
                inner_a = a.expr if isinstance(a, RefExpr) else a
                if isinstance(inner_a, IdentExpr) and inner_a.name in ctx["slice_len_map"]:
                    call_args.append(inner_a.name)
                    call_args.append(ctx["slice_len_map"][inner_a.name])
                elif isinstance(inner_a, IdentExpr) and inner_a.name in ctx["soa_arrays"]:
                    # Pass each SoA field buffer in struct field order
                    sl, _ = ctx["soa_arrays"][inner_a.name]
                    for fl in sl.fields:
                        call_args.append(f"{inner_a.name}__{fl.name}")
                else:
                    call_args.append(self._lower_expr(a, ctx))
            return f"{cs}({', '.join(call_args)})"
        raise Ode2LowerErr(f"{self.src}: line {getattr(expr, 'line', 1)}: unsupported runtime expression `{expr}`")

    def _emit_off_load(self, buf_s, off_s, eb):
        if eb == 1: return f"{buf_s}[{off_s}]"
        if eb == 2: return f"({buf_s}[{off_s}] + ({buf_s}[({off_s}) + 1] << 8))"
        if eb == 4: return f"{buf_s}.u32({off_s})"
        if eb == 8: return f"{buf_s}.u64({off_s})"
        raise Ode2LowerErr(f"{self.src}: unsupported scalar load width {eb}")

    def _emit_strided_load(self, buf_s, idx_s, eb):
        if eb == 1: return f"{buf_s}[{idx_s}]"
        if eb == 2: return f"({buf_s}[({idx_s}) << 1] + ({buf_s}[(({idx_s}) << 1) + 1] << 8))"
        if eb == 4: return f"{buf_s}.u32(({idx_s}) << 2)"
        if eb == 8: return f"{buf_s}.u64(({idx_s}) << 3)"
        raise Ode2LowerErr(f"{self.src}: unsupported strided load width {eb}")

    def _emit_off_store(self, buf_s, off_s, val_s, eb, indent, out):
        if eb == 1:
            out.append(f"{indent}{buf_s}[{off_s}] := {val_s}")
        elif eb == 2:
            out.append(f"{indent}{buf_s}[{off_s}] := ({val_s}) & 255")
            out.append(f"{indent}{buf_s}[({off_s}) + 1] := (({val_s}) >> 8) & 255")
        elif eb == 4:
            out.append(f"{indent}{buf_s}.u32({off_s}) := {val_s}")
        elif eb == 8:
            out.append(f"{indent}{buf_s}.u64({off_s}) := {val_s}")
        else:
            raise Ode2LowerErr(f"{self.src}: unsupported scalar store width {eb}")

    def _emit_strided_store(self, buf_s, idx_s, val_s, eb, indent, out):
        if eb == 1:
            out.append(f"{indent}{buf_s}[{idx_s}] := {val_s}")
        elif eb == 2:
            out.append(f"{indent}{buf_s}[({idx_s}) << 1] := ({val_s}) & 255")
            out.append(f"{indent}{buf_s}[(({idx_s}) << 1) + 1] := (({val_s}) >> 8) & 255")
        elif eb == 4:
            out.append(f"{indent}{buf_s}.u32(({idx_s}) << 2) := {val_s}")
        elif eb == 8:
            out.append(f"{indent}{buf_s}.u64(({idx_s}) << 3) := {val_s}")
        else:
            raise Ode2LowerErr(f"{self.src}: unsupported strided store width {eb}")

    def _lower_loop_invariants(self, invs, ctx, indent, out):
        """Lower `invariant out[0..i] == ...` to `writes out[.. i] = ...` and others to `maintains ...`."""
        fn_name = ctx["fn_name"]
        env_types = ctx["env_types"]
        sl_map = ctx["slice_len_map"]
        for inv in invs:
            if isinstance(inv, BinExpr) and inv.op == "==" and isinstance(inv.lhs, SliceExpr):
                sl_e = inv.lhs
                if isinstance(sl_e.base, IdentExpr) and (sl_e.lo is None or (isinstance(sl_e.lo, IntLit) and sl_e.lo.value == 0)) and sl_e.hi is not None:
                    buf_nm = sl_e.base.name
                    hi_s = self._spec_expr(sl_e.hi, env_types, 64, sl_map)
                    if (fn_name, buf_nm) in self._fn_out_comp_defs:
                        dname, call_args, _, _ = self._fn_out_comp_defs[(fn_name, buf_nm)]
                        out.append(f"{indent}writes {buf_nm}[.. {hi_s}] = {dname}({call_args})")
                        continue
                    rhs = inv.rhs
                    if isinstance(rhs, SliceExpr):
                        rhs = rhs.base
                    rhs_s = self._spec_expr(rhs, env_types, 64, {})
                    out.append(f"{indent}writes {buf_nm}[.. {hi_s}] = {rhs_s}")
                    continue
            out.append(f"{indent}maintains {self._spec_expr(inv, env_types, 64, sl_map)}")

    def _lower_block_stmts(self, blk, ctx, arch, indent, out):
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                use_stack = self._is_frame_on(st.storage, arch)
                pfx = "stack " if use_stack else ""
                hty = self._hl_type_str(st.ty)
                val_s = self._lower_expr(st.expr, ctx)
                out.append(f"{indent}{pfx}let {st.name}: {hty} := {val_s}")
            elif isinstance(st, VarStmt):
                use_stack = self._is_frame_on(st.storage, arch)
                rty = st.ty
                b = rty.base
                if isinstance(b, ArrayType):
                    if st.name in ctx["soa_arrays"]:
                        sl, n = ctx["soa_arrays"][st.name]
                        for fl in sl.fields:
                            sz = n * fl.elem_bytes
                            al_s = f" align {max(fl.elem_bytes, rty.align)}" if max(fl.elem_bytes, rty.align) > 1 else ""
                            out.append(f"{indent}buf {st.name}__{fl.name}[{sz}]{al_s}")
                    else:
                        nbytes, al, _ = type_byte_size(rty, self.tm.structs, self.tm.consts, self.src)
                        al_s = f" align {max(al, rty.align)}" if max(al, rty.align) > 1 else ""
                        out.append(f"{indent}buf {st.name}[{nbytes}]{al_s}")
                elif isinstance(b, NamedType) and b.name in self.tm.structs:
                    sl = self.tm.structs[b.name]
                    if st.name in ctx["addr_taken"] or not sl.all_scalar:
                        al_s = f" align {max(sl.align, rty.align)}" if max(sl.align, rty.align) > 1 else ""
                        out.append(f"{indent}buf {st.name}[{sl.total_bytes}]{al_s}")
                    else:
                        ctx["flat_structs"].add(st.name)
                        pfx = "stack " if use_stack else ""
                        init_map = {}
                        if isinstance(st.init, StructLitExpr):
                            init_map = {k: v for k, v in st.init.fields}
                        for fl in sl.fields:
                            iv = self._lower_expr(init_map[fl.name], ctx) if fl.name in init_map else "0"
                            out.append(f"{indent}{pfx}var {st.name}__{fl.name}: u64 := {iv}")
                else:
                    pfx = "stack " if use_stack else ""
                    hty = self._hl_type_str(rty)
                    iv = self._lower_expr(st.init, ctx) if st.init is not None else "0"
                    out.append(f"{indent}{pfx}var {st.name}: {hty} := {iv}")
            elif isinstance(st, AssignStmt):
                val_s = self._lower_expr(st.expr, ctx)
                tgt = st.target
                if isinstance(tgt, IdentExpr):
                    out.append(f"{indent}{tgt.name} := {val_s}")
                elif isinstance(tgt, FieldExpr):
                    if isinstance(tgt.base, IndexExpr) and isinstance(tgt.base.base, IdentExpr) and tgt.base.base.name in ctx["soa_arrays"]:
                        anm = tgt.base.base.name
                        sl, _ = ctx["soa_arrays"][anm]
                        fl = sl.field_map[tgt.field]
                        idx_s = self._lower_expr(tgt.base.idx, ctx)
                        self._emit_strided_store(f"{anm}__{fl.name}", idx_s, val_s, fl.elem_bytes, indent, out)
                    elif isinstance(tgt.base, IdentExpr) and tgt.base.name in ctx["flat_structs"]:
                        out.append(f"{indent}{tgt.base.name}__{tgt.field} := {val_s}")
                    elif isinstance(tgt.base, IdentExpr) and tgt.base.name in ctx["env_types"]:
                        sn = _base_struct_name(ctx["env_types"][tgt.base.name])
                        if sn and sn in self.tm.structs and tgt.field in self.tm.structs[sn].field_map:
                            fl = self.tm.structs[sn].field_map[tgt.field]
                            self._emit_off_store(tgt.base.name, str(fl.offset), val_s, fl.elem_bytes, indent, out)
                        else:
                            out.append(f"{indent}{self._lower_expr(tgt, ctx)} := {val_s}")
                    else:
                        out.append(f"{indent}{self._lower_expr(tgt, ctx)} := {val_s}")
                elif isinstance(tgt, IndexExpr):
                    bs = self._lower_expr(tgt.base, ctx)
                    ix = self._lower_expr(tgt.idx, ctx)
                    eb = self._array_elem_bytes(ctx["env_types"].get(tgt.base.name)) if isinstance(tgt.base, IdentExpr) else 1
                    self._emit_strided_store(bs, ix, val_s, eb, indent, out)
                else:
                    out.append(f"{indent}{self._lower_expr(tgt, ctx)} := {val_s}")
            elif isinstance(st, ExprStmt):
                out.append(f"{indent}{self._lower_expr(st.expr, ctx)}")
            elif isinstance(st, IfStmt):
                c_s = self._lower_expr(st.cond, ctx)
                out.append(f"{indent}if {c_s} {{")
                self._lower_block_stmts(st.then_blk, ctx, arch, indent + "  ", out)
                if st.else_blk is None:
                    out.append(f"{indent}}}")
                elif isinstance(st.else_blk, IfStmt):
                    out.append(f"{indent}}} else {{")
                    self._lower_block_stmts(Block([st.else_blk], line=st.else_blk.line), ctx, arch, indent + "  ", out)
                    out.append(f"{indent}}}")
                else:
                    out.append(f"{indent}}} else {{")
                    self._lower_block_stmts(st.else_blk, ctx, arch, indent + "  ", out)
                    out.append(f"{indent}}}")
            elif isinstance(st, ForStmt):
                lo_s = self._lower_expr(st.lo, ctx)
                hi_s = self._lower_expr(st.hi, ctx)
                step_s = f" step {st.step}" if st.step != 1 else ""
                out.append(f"{indent}for {st.var} in {lo_s}..{hi_s}{step_s}")
                self._lower_loop_invariants(st.invariants, ctx, indent + "  ", out)
                if st.decreases is not None:
                    out.append(f"{indent}  decreases {self._spec_expr(st.decreases, ctx['env_types'], 64, ctx['slice_len_map'])}")
                out.append(f"{indent}{{")
                self._lower_block_stmts(st.body, ctx, arch, indent + "  ", out)
                out.append(f"{indent}}}")
            elif isinstance(st, WhileStmt):
                c_s = self._lower_expr(st.cond, ctx)
                out.append(f"{indent}while {c_s}")
                self._lower_loop_invariants(st.invariants, ctx, indent + "  ", out)
                if st.decreases is not None:
                    out.append(f"{indent}  decreases {self._spec_expr(st.decreases, ctx['env_types'], 64, ctx['slice_len_map'])}")
                out.append(f"{indent}{{")
                self._lower_block_stmts(st.body, ctx, arch, indent + "  ", out)
                out.append(f"{indent}}}")
            elif isinstance(st, UnrollStmt):
                lo_s = self._lower_expr(st.lo, ctx)
                hi_s = self._lower_expr(st.hi, ctx)
                out.append(f"{indent}unroll {st.var} in {lo_s}..{hi_s} {{")
                self._lower_block_stmts(st.body, ctx, arch, indent + "  ", out)
                out.append(f"{indent}}}")
            elif isinstance(st, JoinStmt):
                out.append(f"{indent}join")
                self._lower_loop_invariants(st.invariants, ctx, indent + "  ", out)
            elif isinstance(st, BreakStmt):
                out.append(f"{indent}break")
            elif isinstance(st, ContinueStmt):
                out.append(f"{indent}continue")
            elif isinstance(st, ReturnStmt):
                if st.expr is None:
                    out.append(f"{indent}return")
                else:
                    out.append(f"{indent}return {self._lower_expr(st.expr, ctx)}")
            elif isinstance(st, DropStmt):
                # Lexical scope marker; already verified statically
                pass
            elif isinstance(st, TargetBlockStmt):
                if arch is None or st.arch == arch:
                    self._lower_block_stmts(st.body, ctx, arch, indent, out)
            elif isinstance(st, Block):
                out.append(f"{indent}{{")
                self._lower_block_stmts(st, ctx, arch, indent + "  ", out)
                out.append(f"{indent}}}")

    def _lower_fn(self, fn):
        params_s, clauses, sl_map, env_types, out_caps, mut_caps, has_pres_all = self._lower_fn_header(fn)
        all_env = dict(env_types)
        all_env.update(self.tm.fn_local_types.get(fn.name, {}))
        addr_taken = self._collect_addr_taken_locals(fn.body)
        ret_s = " -> u64" if fn.ret is not None else ""
        lines = [f"fn {fn.name}({params_s}){ret_s}"]
        for cl in clauses:
            lines.append(f"  {cl}")

        # Check for raw `for <arch> asm { ... }` blocks at top level of `fn.body`
        asm_blocks = [st for st in fn.body.stmts if isinstance(st, AsmBlockStmt)]
        if asm_blocks and len(asm_blocks) == len(fn.body.stmts):
            lines.append("{")
            for ab in asm_blocks:
                lines.append(f"  for {ab.arch} {{")
                for rl in ab.raw_lines:
                    lines.append(f"    {rl}")
                lines.append("  }")
            lines.append("}")
            return "\n".join(lines), has_pres_all

        if self._has_target_specific(fn):
            for arch in ("x86_64", "arm64"):
                ctx = {
                    "fn_name": fn.name, "env_types": all_env, "slice_len_map": sl_map,
                    "soa_arrays": self.tm.fn_soa_arrays.get(fn.name, {}),
                    "addr_taken": addr_taken, "flat_structs": set(),
                }
                lines.append(f"for {arch} {{")
                self._lower_block_stmts(fn.body, ctx, arch, "  ", lines)
                lines.append("}")
        else:
            ctx = {
                "fn_name": fn.name, "env_types": all_env, "slice_len_map": sl_map,
                "soa_arrays": self.tm.fn_soa_arrays.get(fn.name, {}),
                "addr_taken": addr_taken, "flat_structs": set(),
            }
            lines.append("{")
            self._lower_block_stmts(fn.body, ctx, None, "  ", lines)
            lines.append("}")
        return "\n".join(lines), has_pres_all

    def lower(self):
        """Lower the entire `TypedModule` into `(ode_source_text, meta_dict)`."""
        uses_lines = [f'use {u.alias} = "{u.target}"' for u in self.tm.file_ast.uses]
        const_lines = [f"const {nm} = {val}" for nm, val in self.tm.consts.items()]
        word_spec_fns = set()
        for fn in self.tm.fn_order:
            if self._fn_is_word_mode(fn):
                for cl in fn.contracts:
                    if cl.kind == "ensures":
                        for e in cl.items:
                            if isinstance(e, BinExpr) and isinstance(e.rhs, CallExpr) and isinstance(e.rhs.callee, IdentExpr):
                                word_spec_fns.add(e.rhs.callee.name)
        spec_lines = [self._lower_spec_fn(sf, word_mode=(sf.name in word_spec_fns)) for sf in self.tm.spec_order]
        fn_blocks = []
        preserves_all_fns = set()
        extern_c_fns = set()
        for fn in self.tm.fn_order:
            txt, has_pa = self._lower_fn(fn)
            fn_blocks.append(txt)
            if has_pa:
                preserves_all_fns.add(fn.name)
            if fn.extern_abi == "C":
                extern_c_fns.add(fn.name)

        rd_lines = self._emit_rd_helpers()
        sections = []
        if uses_lines: sections.append("\n".join(uses_lines))
        if const_lines: sections.append("\n".join(const_lines))
        if rd_lines: sections.append("\n".join(rd_lines))
        if spec_lines: sections.append("\n".join(spec_lines))
        if self.extra_defs: sections.append("\n".join(self.extra_defs))
        sections.extend(fn_blocks)
        return "\n\n".join(sections) + "\n", {
            "preserves_all_fns": preserves_all_fns,
            "extern_c_fns": extern_c_fns,
            "mod_maps": self.tm.mod_maps,
        }


def compile_ode2_to_lowered_source(text, src="<ode>"):
    """Full Ode 2.0 front-end pipeline: parse -> stage -> typecheck -> lower."""
    from ode2_parse import parse_ode2
    from ode2_proto import stage_file
    from ode2_type import check_module
    ast = parse_ode2(text, src=src)
    staged, mod_maps = stage_file(ast)
    tm = check_module(staged, mod_maps=mod_maps)
    return Lowerer(tm).lower()
