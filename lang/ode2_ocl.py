#!/usr/bin/env python3
"""Pure Ode 2.0 `.acc` contract parser, AST-to-spec-tuple bridge, and printer.

Uses `ode2_parse` as the SINGLE parser for both `.ode` programs and `.acc` contracts (TOOWTDI).
Zero pre-2.0 syntax (`def`, `number`, `word`, `counter`, `layout`, `sequence`, `trace depends on`,
`returns`, single-`=` `ensures`, `if ... then ... else`) is accepted or produced here.
"""
from ode2_parse import (
    parse_ocl, parse_ode2_expr, Ode2ParseErr, call_targets, NAMELESS,
    ConstDecl, SpecFnDecl, ContractDecl, StructDecl, Param, RetSpec, ContractClause, CallingClause,
    TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType,
    Block, LetStmt, ExprStmt,
    IntLit, BoolLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr,
    FieldExpr, IfExpr, CompExpr, ListExpr, WithExpr, RefExpr, OldExpr,
)
from ode2_proto import eval_const_int
from ode2_type import (
    INT_BITS, INT_BYTES, _is_trace_type, _base_struct_name, Ode2TypeErr, contract_interval, check_element_type,
)


class OclErr(Exception):
    """Error parsing or translating an Ode 2.0 `.acc` contract."""


def _is_word_array_type(ty):
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, RefType):
        b = b.inner.base
    return isinstance(b, ArrayType) and isinstance(b.elem.base, IntType) and b.elem.base.name == "u32"


def _is_word_param_type(ty):
    """True when a `spec fn` parameter expects 32-bit `Word` value(s) (`u32` or `&[u32; N]`/`[u32; N]`)."""
    if _is_word_array_type(ty):
        return True
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, PredType):
        b = b.base
    return isinstance(b, IntType) and b.name == "u32"


def _param_width_bits(ty, default=64):
    """Return the declared integer bit width for a `spec fn` parameter type (`u8`/`u16`/`u32`/`u64`)."""
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, PredType):
        b = b.base
    if isinstance(b, RefType):
        b = b.inner.base if isinstance(b.inner, TypeRef) else b.inner
    if isinstance(b, (ArrayType, SliceType)):
        b = b.elem.base if isinstance(b.elem, TypeRef) else b.elem
    if isinstance(b, IntType):
        return {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64, "nat": 64, "int": 64}.get(b.name, default)
    return default


def _type_width_bits(ty):
    if ty is None:
        return 64
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, PredType):
        b = b.base
    if isinstance(b, IntType):
        return INT_BITS[b.name]
    return 64


def _array_elem_bytes(ty):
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


def expr_to_tuple(expr, env_types=None, consts=None, slice_len_map=None, width_bits=64, word_mode=False, allow_old=False, fn_param_types=None, word_mode_fns=None):
    """Convert an Ode 2.0 `ode2_parse` expression AST directly into `kcheck/ode.py`'s internal tuple AST."""
    env_types = env_types or {}
    consts = consts or {}
    slice_len_map = slice_len_map or {}
    fn_param_types = fn_param_types or {}
    word_mode_fns = word_mode_fns or set()
    kw = dict(fn_param_types=fn_param_types, word_mode_fns=word_mode_fns)
    if expr is None:
        return ("num", 0)
    if isinstance(expr, IntLit):
        return ("call", "word", [("num", expr.value)]) if word_mode else ("num", expr.value)
    if isinstance(expr, BoolLit):
        return ("num", 1 if expr.value else 0)
    if isinstance(expr, IdentExpr):
        return ("name", expr.name)
    if isinstance(expr, OldExpr):
        if not allow_old:
            raise OclErr(
                "`old(...)` is only permitted on the right-hand side of a whole `mut` buffer postcondition "
                "(`ensures buf == f(old(buf))`)"
            )
        return expr_to_tuple(expr.expr, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=True, **kw)
    if isinstance(expr, RefExpr):
        return expr_to_tuple(expr.expr, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw)
    if isinstance(expr, UnaryExpr):
        sub = expr_to_tuple(expr.expr, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw)
        if expr.op == "!":
            return ("not", sub)
        if expr.op == "-":
            return ("bin", "-", ("num", 0), sub)
        if expr.op == "~":
            return ("bin", "^", ("num", (1 << width_bits) - 1), sub)
        raise OclErr(f"unsupported unary op {expr.op!r} in spec expression")
    if isinstance(expr, BinExpr):
        op = expr.op
        if word_mode and op not in ("==", "!=", "<", "<=", ">", ">=", "&&", "||", "/", "%"):
            l = expr_to_tuple(expr.lhs, env_types, consts, slice_len_map, 32, True, allow_old=allow_old, **kw)
            rhs_wm = op not in (">>>", "<<<", "<<", ">>")
            r = expr_to_tuple(expr.rhs, env_types, consts, slice_len_map, 32 if rhs_wm else 64, rhs_wm, allow_old=allow_old, **kw)
            wop = "+" if op == "+%" else ("-" if op == "-%" else op)
            return ("bin", wop, l, r)
        l = expr_to_tuple(expr.lhs, env_types, consts, slice_len_map, width_bits, False, allow_old=allow_old, **kw)
        r = expr_to_tuple(expr.rhs, env_types, consts, slice_len_map, width_bits, False, allow_old=allow_old, **kw)
        mod = 1 << width_bits
        if op == "+%":
            return ("bin", "%", ("bin", "+", l, r), ("num", mod))
        if op == "-%":
            return ("bin", "%", ("bin", "-", ("bin", "+", l, ("num", mod)), r), ("num", mod))
        if op == "*%":
            if width_bits == 64:
                return ("bin", "*%", l, r)
            return ("bin", "%", ("bin", "*", l, r), ("num", mod))
        if op == ">>>":
            r_cnt = expr_to_tuple(expr.rhs, env_types, consts, slice_len_map, 64, False, **kw)
            return ("bin", ">>>", l, r_cnt)
        if op == ">>":
            k = eval_const_int(expr.rhs, consts)
            if k is not None and 0 <= k <= 64:
                return ("bin", "/", l, ("num", 1 << k))
            return ("bin", ">>", l, r)
        if op == "<<":
            k = eval_const_int(expr.rhs, consts)
            if k is not None and 0 <= k <= 64:
                return ("bin", "*", l, ("num", 1 << k))
            return ("bin", "<<", l, r)
        return ("bin", op, l, r)
    if isinstance(expr, FieldExpr):
        if expr.field == "len":
            if isinstance(expr.base, IdentExpr) and expr.base.name in slice_len_map:
                return ("name", slice_len_map[expr.base.name])
            if isinstance(expr.base, IdentExpr) and expr.base.name in env_types:
                bt = env_types[expr.base.name]
                ib = bt.base.inner.base if isinstance(bt.base, RefType) else bt.base
                if isinstance(ib, ArrayType):
                    n = eval_const_int(ib.length, consts)
                    if n is not None:
                        return ("num", n)
            return ("call", "len", [expr_to_tuple(expr.base, env_types, consts, slice_len_map, width_bits, False, allow_old=allow_old, **kw)])
        return ("field", expr_to_tuple(expr.base, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw), expr.field)
    if isinstance(expr, IndexExpr):
        b = expr_to_tuple(expr.base, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw)
        ix = expr_to_tuple(expr.idx, env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw)
        return ("index", b, ix)
    if isinstance(expr, SliceExpr):
        b = expr_to_tuple(expr.base, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw)
        lo = expr_to_tuple(expr.lo, env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw) if expr.lo else ("num", 0)
        hi = expr_to_tuple(expr.hi, env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw) if expr.hi else ("call", "len", [b])
        return ("slice", b, lo, hi)
    if isinstance(expr, CallExpr):
        if isinstance(expr.callee, IdentExpr):
            nm = expr.callee.name
            if nm in INT_BITS and len(expr.args) == 1:
                w = INT_BITS[nm]
                a0 = expr_to_tuple(expr.args[0], env_types, consts, slice_len_map, width_bits, False, allow_old=allow_old, **kw)
                if word_mode and nm == "u32":
                    return ("call", "word", [a0])
                return ("bin", "%", a0, ("num", 1 << w)) if w < 64 else a0
            if nm == "select" and len(expr.args) == 3:
                return (
                    "ifx",
                    expr_to_tuple(expr.args[0], env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw),
                    expr_to_tuple(expr.args[1], env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw),
                    expr_to_tuple(expr.args[2], env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw),
                )
            if nm in ("lo", "hi", "counter", "words") and len(expr.args) == 1:
                a0 = expr_to_tuple(expr.args[0], env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw)
                return ("call", nm, [a0])
            if nm == "bytes_of" and len(expr.args) == 1:
                a0 = expr_to_tuple(expr.args[0], env_types, consts, slice_len_map, 32, True, allow_old=allow_old, **kw)
                return ("call", "bytes_of", [a0])
            if word_mode and nm in ("rotr", "rotl") and len(expr.args) == 2:
                a0 = expr_to_tuple(expr.args[0], env_types, consts, slice_len_map, 32, True, allow_old=allow_old, **kw)
                a1 = expr_to_tuple(expr.args[1], env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw)
                return ("bin", ">>>" if nm == "rotr" else "<<<", a0, a1)
            if nm == "le_bytes" and len(expr.args) == 2:
                w_e = expr_to_tuple(expr.args[0], env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw)
                xs_e = expr_to_tuple(expr.args[1], env_types, consts, slice_len_map, width_bits, False, allow_old=allow_old, **kw)
                return ("call", "le_bytes", [w_e, xs_e])
            ptys = fn_param_types.get(nm)
            if ptys is not None and len(ptys) == len(expr.args):
                callee_wm = nm in word_mode_fns
                args = [
                    expr_to_tuple(
                        a, env_types, consts, slice_len_map,
                        32 if (callee_wm and _is_word_param_type(pty)) else _param_width_bits(pty, default=width_bits),
                        callee_wm and _is_word_param_type(pty),
                        allow_old=allow_old, **kw,
                    )
                    for a, pty in zip(expr.args, ptys)
                ]
            else:
                args = [expr_to_tuple(a, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw) for a in expr.args]
            return ("call", nm, args)
        if isinstance(expr.callee, FieldExpr) and isinstance(expr.callee.base, IdentExpr):
            nm = f"{expr.callee.base.name}.{expr.callee.field}"
            args = [expr_to_tuple(a, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw) for a in expr.args]
            return ("call", nm, args)
        raise OclErr(f"unsupported call target `{expr.callee}` in spec expression")
    if isinstance(expr, IfExpr):
        c = expr_to_tuple(expr.cond, env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw)
        t = block_to_tuple(expr.then_blk, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw)
        e = (expr_to_tuple(expr.else_blk, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw)
             if isinstance(expr.else_blk, IfExpr)
             else block_to_tuple(expr.else_blk, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw))
        return ("ifx", c, t, e)
    if isinstance(expr, CompExpr):
        sub_env = dict(env_types)
        sub_env[expr.var] = TypeRef(base=IntType("u64", line=expr.line), line=expr.line)
        sub_slm = dict(slice_len_map) if slice_len_map else None
        if sub_slm is not None:
            sub_slm.pop(expr.var, None)
        b = expr_to_tuple(expr.body, sub_env, consts, sub_slm, width_bits, word_mode, allow_old=allow_old, **kw)
        lo = expr_to_tuple(expr.lo, env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw)
        hi = expr_to_tuple(expr.hi, env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw)
        return ("each", b, expr.var, lo, hi)
    if isinstance(expr, ListExpr):
        return ("list", [expr_to_tuple(x, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw) for x in expr.elems])
    if isinstance(expr, WithExpr):
        b = expr_to_tuple(expr.base, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, **kw)
        puts = [
            (
                expr_to_tuple(k, env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw),
                expr_to_tuple(v, env_types, consts, slice_len_map, 64, False, allow_old=allow_old, **kw),
            )
            for k, v in expr.puts
        ]
        return ("with", b, puts)
    raise OclErr(f"unsupported Ode 2.0 spec expression `{type(expr).__name__}`")


def block_to_body_stmts(blk, env_types=None, consts=None, slice_len_map=None, width_bits=64, word_mode=False, allow_old=False, fn_param_types=None, word_mode_fns=None):
    """Convert an Ode 2.0 `Block` into `kcheck/ode.py`'s `body` statement list `[('set', ...), ('expr', ...)]`."""
    cur_env = dict(env_types or {})
    cur_slm = dict(slice_len_map) if slice_len_map else None
    kw = dict(fn_param_types=fn_param_types, word_mode_fns=word_mode_fns)
    stmts = []
    for st in blk.stmts:
        if isinstance(st, LetStmt):
            ew = _type_width_bits(st.ty) if st.ty else width_bits
            as_words = word_mode and (st.ty is None or _is_word_param_type(st.ty))
            stmts.append(("set", st.name, expr_to_tuple(st.expr, cur_env, consts, cur_slm, ew, as_words, allow_old=allow_old, **kw)))
            if st.ty:
                cur_env[st.name] = st.ty
            else:
                cur_env.pop(st.name, None)
            if cur_slm is not None:
                cur_slm.pop(st.name, None)
        elif isinstance(st, ExprStmt) and blk.tail_expr is None:
            stmts.append(("expr", expr_to_tuple(st.expr, cur_env, consts, cur_slm, width_bits, word_mode, allow_old=allow_old, **kw)))
    if blk.tail_expr is not None:
        stmts.append(("expr", expr_to_tuple(blk.tail_expr, cur_env, consts, cur_slm, width_bits, word_mode, allow_old=allow_old, **kw)))
    return stmts


def block_to_tuple(blk, env_types=None, consts=None, slice_len_map=None, width_bits=64, word_mode=False, allow_old=False, fn_param_types=None, word_mode_fns=None):
    """Convert an Ode 2.0 `Block` into a single tuple expression (wrapping `let`s as `('let', ...)`)."""
    stmts = block_to_body_stmts(blk, env_types, consts, slice_len_map, width_bits, word_mode, allow_old=allow_old, fn_param_types=fn_param_types, word_mode_fns=word_mode_fns)
    if not stmts:
        return ("num", 0)
    res = stmts[-1][1]
    for kind, nm, val in reversed([(s[0], s[1], s[2]) for s in stmts[:-1] if s[0] == "set"]):
        res = ("let", nm, val, res)
    return res


def _emit_scalar_req_tuples(var_name, ty, consts, asks):
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, PredType):
        _emit_scalar_req_tuples(var_name, b.base, consts, asks)
        p_t = expr_to_tuple(b.pred, {}, consts)
        if b.var != var_name:
            p_t = _rename_tuple_var(p_t, b.var, var_name)
        asks.append(p_t)
        return
    if isinstance(b, PrimType) and b.name == "bool":
        asks.append(("bin", "<", ("name", var_name), ("num", 2)))
        return
    if isinstance(b, IntType):
        bits = INT_BITS[b.name]
        hi = eval_const_int(b.hi, consts) if b.hi is not None else None
        if bits < 64 and (hi is None or hi + int(b.inclusive) > 1 << bits):
            asks.append(("bin", "<", ("name", var_name), ("num", 1 << bits)))
        if b.lo is not None:
            lo_t = expr_to_tuple(b.lo, {}, consts)
            if lo_t != ("num", 0):
                asks.append(("bin", ">=", ("name", var_name), lo_t))
        if b.hi is not None:
            hi_t = expr_to_tuple(b.hi, {}, consts)
            op = "<=" if b.inclusive else "<"
            asks.append(("bin", op, ("name", var_name), hi_t))


def _rename_tuple_var(e, old, new):
    if not isinstance(e, tuple) or old == new:
        return e
    if e[0] == "name":
        return ("name", new) if e[1] == old else e
    if e[0] == "call":
        return ("call", e[1], [_rename_tuple_var(a, old, new) for a in e[2]])
    if e[0] == "let":
        # ("let", binder, val_expr, body_expr)
        v = e[1]
        val_r = _rename_tuple_var(e[2], old, new)
        if v == old:
            return ("let", v, val_r, e[3])
        if v == new:
            fresh = f"__r_{v}"
            body_a = _rename_tuple_var(e[3], v, fresh)
            return ("let", fresh, val_r, _rename_tuple_var(body_a, old, new))
        return ("let", v, val_r, _rename_tuple_var(e[3], old, new))
    if e[0] == "each":
        v = e[2]
        lo_r = _rename_tuple_var(e[3], old, new)
        hi_r = _rename_tuple_var(e[4], old, new)
        if v == old:
            return ("each", e[1], v, lo_r, hi_r)
        if v == new:
            fresh = f"__r_{v}"
            body_a = _rename_tuple_var(e[1], v, fresh)
            return ("each", _rename_tuple_var(body_a, old, new), fresh, lo_r, hi_r)
        return ("each", _rename_tuple_var(e[1], old, new), v, lo_r, hi_r)
    if e[0] == "list":
        return ("list", [_rename_tuple_var(x, old, new) for x in e[1]])
    if e[0] == "with":
        return ("with", _rename_tuple_var(e[1], old, new),
                [(_rename_tuple_var(k, old, new), _rename_tuple_var(v, old, new)) for k, v in e[2]])
    return tuple(_rename_tuple_var(x, old, new) for x in e)


def split_conj_clauses(exprs):
    """Flatten top-level `&&` conjunctions and drop literal `true` clauses."""
    out = []
    for e in exprs:
        if isinstance(e, BoolLit) and e.value:
            continue
        if isinstance(e, BinExpr) and e.op == "&&":
            out.extend(split_conj_clauses([e.lhs, e.rhs]))
        else:
            out.append(e)
    return out


def _is_triv_true(e):
    return (
        isinstance(e, BinExpr)
        and e.op == "=="
        and isinstance(e.lhs, IntLit)
        and isinstance(e.rhs, IntLit)
        and e.lhs.value == e.rhs.value
    )


def _mk_and(a, b, line=0):
    if _is_triv_true(a):
        return b
    if _is_triv_true(b):
        return a
    return BinExpr("&&", a, b, line=line)


def _block_single_expr(blk, err_cls, src, line):
    if isinstance(blk, IfExpr):
        return blk
    if isinstance(blk, Block) and not blk.stmts and blk.tail_expr is not None:
        return blk.tail_expr
    raise err_cls(f"{src}: line {line}: conditional assertion branch must be a single boolean expression")


def desugar_prop_expr(e, bool_names=(), err_cls=OclErr, src="<ocl>"):
    """Desugar a boolean assertion (`&&`, `||`, `!`, `!=`, `if c { P } else { Q }`, comparisons,
    `true`/`false`, bare bool var) into pure `&&`/`||`/(`==`, `<`, `<=`, `>`, `>=`) AST."""
    ln = getattr(e, "line", 0)
    if isinstance(e, BoolLit):
        if e.value:
            return BinExpr("==", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
        return BinExpr("<", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
    if isinstance(e, UnaryExpr) and e.op == "!":
        return negate_prop_expr(e.expr, bool_names=bool_names, err_cls=err_cls, src=src)
    if isinstance(e, BinExpr):
        if e.op == "&&":
            return _mk_and(
                desugar_prop_expr(e.lhs, bool_names=bool_names, err_cls=err_cls, src=src),
                desugar_prop_expr(e.rhs, bool_names=bool_names, err_cls=err_cls, src=src),
                line=ln,
            )
        if e.op == "||":
            return BinExpr(
                "||",
                desugar_prop_expr(e.lhs, bool_names=bool_names, err_cls=err_cls, src=src),
                desugar_prop_expr(e.rhs, bool_names=bool_names, err_cls=err_cls, src=src),
                line=ln,
            )
        if e.op == "!=":
            return BinExpr(
                "||",
                BinExpr("<", e.lhs, e.rhs, line=ln),
                BinExpr(">", e.lhs, e.rhs, line=ln),
                line=ln,
            )
        if e.op in ("==", "<", "<=", ">", ">="):
            return e
        raise err_cls(f"{src}: line {ln}: expected a boolean comparison or logical expression, not `{format_expr(e)}`")
    if isinstance(e, IfExpr):
        c_pos = desugar_prop_expr(e.cond, bool_names=bool_names, err_cls=err_cls, src=src)
        c_neg = negate_prop_expr(e.cond, bool_names=bool_names, err_cls=err_cls, src=src)
        t_e = desugar_prop_expr(_block_single_expr(e.then_blk, err_cls, src, ln), bool_names=bool_names, err_cls=err_cls, src=src)
        if e.else_blk is None:
            e_e = BinExpr("==", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
        else:
            e_e = desugar_prop_expr(_block_single_expr(e.else_blk, err_cls, src, ln), bool_names=bool_names, err_cls=err_cls, src=src)
        return BinExpr("||", _mk_and(c_pos, t_e, line=ln), _mk_and(c_neg, e_e, line=ln), line=ln)
    if isinstance(e, IdentExpr) and e.name in bool_names:
        return BinExpr("==", e, IntLit(1, line=ln), line=ln)
    raise err_cls(f"{src}: line {ln}: expected a boolean assertion, not `{format_expr(e)}`")


def negate_prop_expr(e, bool_names=(), err_cls=OclErr, src="<ocl>"):
    """Exact logical negation of a boolean assertion into pure `&&`/`||`/comparisons."""
    ln = getattr(e, "line", 0)
    if isinstance(e, BoolLit):
        if e.value:
            return BinExpr("<", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
        return BinExpr("==", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
    if isinstance(e, UnaryExpr) and e.op == "!":
        return desugar_prop_expr(e.expr, bool_names=bool_names, err_cls=err_cls, src=src)
    if isinstance(e, BinExpr):
        if e.op == "&&":
            return BinExpr(
                "||",
                negate_prop_expr(e.lhs, bool_names=bool_names, err_cls=err_cls, src=src),
                negate_prop_expr(e.rhs, bool_names=bool_names, err_cls=err_cls, src=src),
                line=ln,
            )
        if e.op == "||":
            return _mk_and(
                negate_prop_expr(e.lhs, bool_names=bool_names, err_cls=err_cls, src=src),
                negate_prop_expr(e.rhs, bool_names=bool_names, err_cls=err_cls, src=src),
                line=ln,
            )
        if e.op == "==":
            return BinExpr("||", BinExpr("<", e.lhs, e.rhs, line=ln), BinExpr(">", e.lhs, e.rhs, line=ln), line=ln)
        if e.op == "!=":
            return BinExpr("==", e.lhs, e.rhs, line=ln)
        flip = {"<": ">=", "<=": ">", ">": "<=", ">=": "<"}
        if e.op in flip:
            return BinExpr(flip[e.op], e.lhs, e.rhs, line=ln)
        raise err_cls(f"{src}: line {ln}: cannot negate `{format_expr(e)}` as a boolean assertion")
    if isinstance(e, IfExpr):
        c_pos = desugar_prop_expr(e.cond, bool_names=bool_names, err_cls=err_cls, src=src)
        c_neg = negate_prop_expr(e.cond, bool_names=bool_names, err_cls=err_cls, src=src)
        t_n = negate_prop_expr(_block_single_expr(e.then_blk, err_cls, src, ln), bool_names=bool_names, err_cls=err_cls, src=src)
        if e.else_blk is None:
            e_n = BinExpr("<", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
        else:
            e_n = negate_prop_expr(_block_single_expr(e.else_blk, err_cls, src, ln), bool_names=bool_names, err_cls=err_cls, src=src)
        return BinExpr("||", _mk_and(c_pos, t_n, line=ln), _mk_and(c_neg, e_n, line=ln), line=ln)
    if isinstance(e, IdentExpr) and e.name in bool_names:
        return BinExpr("==", e, IntLit(0, line=ln), line=ln)
    raise err_cls(f"{src}: line {ln}: cannot negate `{format_expr(e)}` as a boolean assertion")


def _tuple_mentions_any(e, names):
    if not isinstance(e, tuple) or not e:
        return False
    if e[0] == "name":
        return e[1] in names
    return any(
        _tuple_mentions_any(x, names) if isinstance(x, tuple)
        else any(_tuple_mentions_any(y, names) for y in x) if isinstance(x, list)
        else False
        for x in e[1:]
    )


def _contract_decl_to_dict(cd, consts, word_mode_fns, fn_param_types=None):
    """Translate an Ode 2.0 `ContractDecl` into `kcheck/ode.py`'s internal contract dict."""
    args = []
    asks = []
    aligns = []
    disjoint = []
    leaves = []
    spoils = []
    conditions = []
    post_facts = []
    returns = None
    result_name = None
    result_dep = None
    ret_from, ret_below = contract_interval(cd.ret.ty, consts, 'contract result') if cd.ret else (0, None)
    stack = None
    needs = []
    decreases = None
    trace = []
    trace_exprs = []
    slice_len_map = {}
    env_types = {p.name: p.ty for p in cd.params}
    ref_params = []
    out_caps = set()
    mut_caps = set()
    ro_bytes_caps = set()
    out_bytes_caps = set()
    cap_byte_lens = {}
    cap_elem_bytes = {}
    out_bounds = []
    reg_bounds = []

    # Word-mode contract if any `&mut [u32; N]` param exists, OR an `&out [u32; N]` ensures a `[u32; N]` word-mode spec fn (not `le_bytes`).
    has_word_out = any(
        isinstance(p.ty.base, RefType) and p.ty.base.mode == "out" and _is_word_array_type(p.ty.base.inner)
        for p in cd.params
    )
    ensures_word_fn = False
    if has_word_out:
        for cl in cd.contracts:
            if cl.kind == "ensures":
                for it in cl.items:
                    if isinstance(it, BinExpr) and it.op == "==" and isinstance(it.rhs, CallExpr) and isinstance(it.rhs.callee, IdentExpr):
                        if it.rhs.callee.name in word_mode_fns:
                            ensures_word_fn = True
    word_mode = ensures_word_fn or any(
        isinstance(p.ty.base, RefType) and p.ty.base.mode == "mut" and _is_word_array_type(p.ty.base.inner)
        for p in cd.params
    )

    for p in cd.params:
        b = p.ty.base
        if not isinstance(b, RefType) and isinstance(b, (ArrayType, SliceType)):
            p.ty = TypeRef(base=RefType(mode="ref", inner=p.ty, exit_type=None, line=p.line), align=p.ty.align, line=p.line)
            b = p.ty.base
        if isinstance(b, RefType):
            check_element_type(b, f'contract parameter `{p.name}`')
            al = max(p.ty.align, b.inner.align)
            if al >= 2:
                aligns.append((p.name, al))
            ib = b.inner.base
            if isinstance(ib, SliceType):
                eb = _array_elem_bytes(b.inner)
                if eb != 1:
                    raise OclErr(
                        f"contract param `{p.name}`: dynamic slice `[]T` only supports 1-byte `u8` elements "
                        f"(use fixed-size `[N]T` for multi-byte elements)"
                    )
                ln_nm = f"{p.name}_len"
                slice_len_map[p.name] = ln_nm
                args.append((p.name, f"{ln_nm} bytes"))
                args.append((ln_nm, "number"))
                trace.append(ln_nm)
                if b.mode != "out" and _is_trace_type(p.ty):
                    trace.append(p.name)
                ref_params.append((p.name, b.mode))
            elif isinstance(ib, ArrayType):
                n = eval_const_int(ib.length, consts)
                if n is None or n <= 0:
                    raise OclErr(f"contract param `{p.name}` array length must be a positive constant")
                eb = _array_elem_bytes(b.inner)
                # A read-only word array still supplies words when the
                # result is serialized to bytes. Only an output may use the
                # byte writer for the elements of a numeric array.
                if (b.mode == "ref" or word_mode) and _is_word_array_type(ib):
                    args.append((p.name, f"{n} u32"))
                else:
                    args.append((p.name, f"{n * eb} bytes"))
                    cap_byte_lens[p.name] = n * eb
                    cap_elem_bytes[p.name] = eb
                    if b.mode == "ref":
                        ro_bytes_caps.add(p.name)
                    elif b.mode == "out":
                        out_bytes_caps.add(p.name)
                if b.mode != "out" and _is_trace_type(p.ty):
                    trace.append(p.name)
                ref_params.append((p.name, b.mode))
            else:
                raise OclErr(f"contract param `{p.name}` has unsupported capability target `{ib}`")
            if b.mode == "out":
                out_caps.add(p.name)
            elif b.mode == "mut":
                mut_caps.add(p.name)
        else:
            if word_mode and isinstance(b, IntType) and b.name == "u64":
                args.append((p.name, "counter"))
            else:
                args.append((p.name, "number"))
            _emit_scalar_req_tuples(p.name, p.ty, consts, asks)
            if _is_trace_type(p.ty):
                trace.append(p.name)

    # Automatic disjointness between exclusive `&out`/`&mut` capabilities and all other ref params
    for i in range(len(ref_params)):
        nm_i, m_i = ref_params[i]
        for j in range(i + 1, len(ref_params)):
            nm_j, m_j = ref_params[j]
            if m_i in ("out", "mut") or m_j in ("out", "mut"):
                disjoint.append(([nm_i, nm_j], 1))

    ret_var = cd.ret.name if (cd.ret and cd.ret.name) else "result"
    ret_wbits = _type_width_bits(cd.ret.ty) if cd.ret else 64
    bool_names = {
        p.name for p in cd.params
        if isinstance(p.ty.base, PrimType) and p.ty.base.name == "bool"
    }
    if cd.ret is not None and isinstance(cd.ret.ty.base, PrimType) and cd.ret.ty.base.name == "bool":
        bool_names.add(ret_var)
        bool_names.add("result")

    def _extract_ocl_buf_bound(e, caps, kw):
        if not (isinstance(e, BinExpr) and e.op in ("<", "<=")):
            return None
        lhs = e.lhs
        nm = None
        off_v = None
        sz_v = None
        if (
            isinstance(lhs, CallExpr)
            and isinstance(lhs.callee, FieldExpr)
            and isinstance(lhs.callee.base, IdentExpr)
            and lhs.callee.base.name in caps
            and lhs.callee.field in ("u16", "u32", "u64")
            and len(lhs.args) == 1
        ):
            nm = lhs.callee.base.name
            off_v = eval_const_int(lhs.args[0], consts)
            sz_v = {"u16": 2, "u32": 4, "u64": 8}[lhs.callee.field]
        elif isinstance(lhs, IndexExpr) and isinstance(lhs.base, IdentExpr) and lhs.base.name in caps:
            nm = lhs.base.name
            idx_v = eval_const_int(lhs.idx, consts)
            eb_v = cap_elem_bytes.get(nm, 1)
            if idx_v is not None:
                off_v = idx_v * eb_v
                sz_v = eb_v
        if nm is None:
            return None
        bd_v = eval_const_int(e.rhs, consts)
        if bd_v is None or off_v is None or sz_v not in (1, 2, 4, 8):
            raise OclErr(f"`{kw}` buffer bound on `{nm}` requires constant offset and bound")
        eff_bd = bd_v + 1 if e.op == "<=" else bd_v
        if eff_bd <= 0:
            raise OclErr(f"`{kw}` buffer bound on `{nm}` must have a positive exclusive upper bound")
        total_b = cap_byte_lens.get(nm, 0)
        if off_v < 0 or off_v + sz_v > total_b:
            raise OclErr(f"`{kw}` buffer bound `{nm}` at byte +{off_v} ({sz_v} B) exceeds buffer size {total_b} B")
        return (nm, off_v, sz_v, eff_bd)

    for cl in cd.contracts:
        if cl.kind == "requires":
            for e in split_conj_clauses(cl.items):
                if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
                    if e.callee.name == "aligned" and len(e.args) == 2 and isinstance(e.args[0], IdentExpr):
                        al = eval_const_int(e.args[1], consts)
                        if al is None or al < 2 or (al & (al - 1)) != 0:
                            raise OclErr(f"requires aligned({e.args[0].name}, ...): alignment must be a power of two >= 2")
                        aligns.append((e.args[0].name, al))
                        continue
                    if e.callee.name == "disjoint" and len(e.args) >= 3:
                        gran = eval_const_int(e.args[-1], consts)
                        bufs = [a.name for a in e.args[:-1] if isinstance(a, IdentExpr)]
                        if gran is None or gran < 1 or (gran & (gran - 1)) != 0 or len(bufs) != len(e.args) - 1:
                            raise OclErr("invalid `requires disjoint(...)`")
                        if ([bufs, gran] not in [[b, g] for b, g in disjoint]):
                            disjoint.append((bufs, gran))
                        continue
                rb = _extract_ocl_buf_bound(e, ro_bytes_caps, "requires")
                if rb is not None:
                    if rb not in reg_bounds:
                        reg_bounds.append(rb)
                    continue
                asks.append(expr_to_tuple(e, env_types, consts, slice_len_map, 64, False))
        elif cl.kind == "ensures":
            for e in split_conj_clauses(cl.items):
                ob = _extract_ocl_buf_bound(e, out_bytes_caps, "ensures")
                if ob is not None:
                    if ob not in out_bounds:
                        out_bounds.append(ob)
                    continue
                if isinstance(e, BinExpr) and e.op == "==" and isinstance(e.lhs, IdentExpr):
                    ln = e.lhs.name
                    if ln == ret_var and cd.ret is not None and returns is None:
                        returns = expr_to_tuple(
                            e.rhs, env_types, consts, slice_len_map, ret_wbits, False,
                            allow_old=bool(mut_caps),
                            fn_param_types=fn_param_types, word_mode_fns=word_mode_fns,
                        )
                        continue
                    if ln in out_caps or ln in mut_caps:
                        eb = _array_elem_bytes(env_types[ln])
                        rhs_t = expr_to_tuple(
                            e.rhs, env_types, consts, slice_len_map,
                            32 if word_mode else (eb * 8 if eb > 1 else 64),
                            word_mode, allow_old=bool(mut_caps),
                            fn_param_types=fn_param_types, word_mode_fns=word_mode_fns,
                        )
                        if not word_mode and eb > 1 and isinstance(e.rhs, CompExpr):
                            rhs_t = ("call", "le_bytes", [("num", eb), rhs_t])
                        leaves.append(dict(name=ln, index=None, expr=rhs_t, each=None, part=None, cond=None))
                        if word_mode and isinstance(e.rhs, CallExpr) and isinstance(e.rhs.callee, IdentExpr):
                            word_mode_fns.add(e.rhs.callee.name)
                        continue
                pf_ast = desugar_prop_expr(e, bool_names=bool_names, err_cls=OclErr)
                pf_tup = expr_to_tuple(
                    pf_ast, env_types, consts, slice_len_map, 64, False,
                    allow_old=False,
                    fn_param_types=fn_param_types, word_mode_fns=word_mode_fns,
                )
                post_facts.append(pf_tup)
        elif cl.kind == "reveal":
            for e in cl.items:
                t = expr_to_tuple(e, env_types, consts, slice_len_map, 64, False)
                if t[0] == "name":
                    trace.append(t[1])
                else:
                    trace_exprs.append(t)
        elif cl.kind == "stack":
            e_t = expr_to_tuple(cl.items[0], env_types, consts, slice_len_map, 64, False)
            stack = e_t[1] if e_t[0] == "num" else ("grows", e_t)
        elif cl.kind == "needs":
            for feat in cl.items:
                needs.append((feat, None))
        elif cl.kind == "decreases":
            decreases = expr_to_tuple(cl.items[0], env_types, consts, slice_len_map, 64, False)

    # Deduplicate trace names while preserving order
    trace = list(dict.fromkeys(trace))
    # Deduplicate aligns / disjoint
    aligns = list(dict.fromkeys(aligns))

    calling = None
    if cd.calling is not None:
        in_map = None
        if cd.calling.args:
            in_map = {}
            for item in cd.calling.args:
                if isinstance(item, tuple):
                    in_map[item[0]] = item[1]
        out_reg = cd.calling.ret[0] if cd.calling.ret else None
        pres = list(cd.calling.preserves) if (cd.calling.preserves or cd.calling.preserves_all) else None
        pvec = list(cd.calling.preserves_vec) if cd.calling.preserves_vec else None
        calling = {"in": in_map, "out": out_reg, "preserves": pres, "preserves_vec": pvec}

    if stack is None:
        raise OclErr(f"contract `{cd.name or '<nameless>'}` must declare `stack(...)`")
    if returns is not None and ret_var != "result" and post_facts:
        post_facts = [_rename_tuple_var(pf, ret_var, "result") for pf in post_facts]
    if cd.ret is not None and returns is None:
        if any(_tuple_mentions_any(pf, {ret_var, "result"}) for pf in post_facts):
            result_name = ret_var
            if not _is_trace_type(cd.ret.ty):
                result_dep = [a for a, _ in args if a not in out_caps]
        else:
            raise OclErr(f"contract `{cd.name or '<nameless>'}` needs an equation for result `{ret_var}`")
    if not (leaves or spoils or conditions or post_facts or returns is not None):
        raise OclErr(f"contract `{cd.name or '<nameless>'}` must declare an `ensures` clause")

    return dict(
        args=args, ref_modes=dict(ref_params), asks=asks, given=[], leaves=leaves, spoils=spoils,
        returns=returns, result_name=result_name, ret_from=ret_from, ret_below=ret_below,
        out_bounds=out_bounds, reg_bounds=reg_bounds, post_facts=post_facts, stack=stack, calls=[],
        needs=needs, decreases=decreases, aligns=aligns, disjoint=disjoint,
        trace=trace, trace_exprs=trace_exprs, result_dep=result_dep,
        conditions=conditions, calling=calling,
    )


def parse_ocl_file(text, src="<ocl>", default_name=NAMELESS):
    """Parse pure Ode 2.0 `.acc` text strictly via `ode2_parse`, returning `(consts_raw, fns, contracts)`.

    Refuses all pre-2.0 syntax (`def`, `number`, `word`, `counter`, `layout`, `sequence`,
    `returns`, `trace depends on`, single-`=` `ensures`)."""
    try:
        ast = parse_ocl(text, src=src)
    except Ode2ParseErr as exc:
        raise OclErr(str(exc)) from exc

    consts_raw = {}
    consts_val = {}
    spec_decls = []
    contract_decls = []

    for it in ast.items:
        if isinstance(it, ConstDecl):
            consts_raw[it.name] = expr_to_tuple(it.expr, {}, consts_val)
            v = eval_const_int(it.expr, consts_val, src)
            if v is not None:
                consts_val[it.name] = v
        elif isinstance(it, SpecFnDecl):
            spec_decls.append(it)
        elif isinstance(it, ContractDecl):
            contract_decls.append(it)
        else:
            raise OclErr(f"{src}: line {it.line}: unexpected `{type(it).__name__}` in `.acc` contract file")

    fn_param_types = {sf.name: [p.ty for p in sf.params] for sf in spec_decls}
    # The built-in words(bytes) produces word values even with no word parameters.
    word_mode_fns = {'words'} - fn_param_types.keys()
    for sf in spec_decls:
        if _is_word_array_type(sf.ret_ty) and any(_is_word_array_type(p.ty) for p in sf.params):
            word_mode_fns.add(sf.name)
        elif isinstance(sf.ret_ty.base, IntType) and sf.ret_ty.base.name == "u32" and any(
            isinstance(p.ty.base, IntType) and p.ty.base.name == "u32" for p in sf.params
        ):
            # Scalar `u32 -> u32` word helper (e.g. SHA-256 `sm_s0`) using 32-bit word rotate/shift
            if ">>>" in format_block_inline(sf.body):
                word_mode_fns.add(sf.name)
    changed = True
    while changed:
        changed = False
        for sf in spec_decls:
            if (sf.name not in word_mode_fns and _is_word_array_type(sf.ret_ty)
                    and any(isinstance(c, IdentExpr) and c.name in word_mode_fns for c in call_targets(sf.body))):
                word_mode_fns.add(sf.name)
                changed = True
    contracts = {}
    for cd in contract_decls:
        cname = cd.name if cd.name is not None else default_name
        if cname in contracts:
            raise OclErr(f"{src}: line {cd.line}: duplicate `contract {cname}`")
        try:
            contracts[cname] = _contract_decl_to_dict(cd, consts_val, word_mode_fns, fn_param_types=fn_param_types)
        except Ode2TypeErr as exc:
            raise OclErr(f'{src}: line {cd.line}: {exc}') from exc

    fns = {}
    for sf in spec_decls:
        env_types = {p.name: p.ty for p in sf.params}
        wmode = sf.name in word_mode_fns
        eb = _array_elem_bytes(sf.ret_ty)
        wbits = (eb * 8) if (eb > 1 and isinstance(sf.ret_ty.base, ArrayType)) else _type_width_bits(sf.ret_ty)
        body = block_to_body_stmts(sf.body, env_types, consts_val, {}, width_bits=wbits, word_mode=wmode, fn_param_types=fn_param_types, word_mode_fns=word_mode_fns)
        if not wmode and eb > 1 and isinstance(sf.ret_ty.base, ArrayType) and body and body[-1][0] == "expr":
            # Wrap `[u16|u32|u64; N]` spec fn return in `le_bytes(eb, ...)` unless already wrapped
            last_e = body[-1][1]
            if not (isinstance(last_e, tuple) and last_e[0] == "call" and last_e[1] == "le_bytes"):
                body[-1] = ("expr", ("call", "le_bytes", [("num", eb), last_e]))
        fns[sf.name] = ([p.name for p in sf.params], body)

    return consts_raw, fns, contracts


def parse_ocl_expr(text, src="<expr>"):
    """Parse a single Ode 2.0 specification expression into `kcheck/ode.py`'s internal tuple AST."""
    try:
        e = parse_ode2_expr(text, src=src)
    except Ode2ParseErr as exc:
        raise OclErr(str(exc)) from exc
    return expr_to_tuple(e)


# --- Pure Ode 2.0 `.acc` Pretty-Printer (Deterministic Canonical Formatting) ---

def _format_bound(e):
    s = format_expr(e)
    if not isinstance(e, (IntLit, IdentExpr)):
        return f"({s})"
    return s


def format_type(ty, *, leading_vt=False):
    """Format an Ode 2.0 `TypeRef` or `BaseType` canonically in Round 2 `mode` syntax (per-type `vartime`)."""
    if isinstance(ty, TypeRef):
        is_vt = bool(ty.trace or leading_vt)
        al = f" align({ty.align})" if ty.align >= 2 else ""
        b = ty.base
        if isinstance(b, (ArrayType, SliceType, RefType)):
            return format_type(b, leading_vt=is_vt) + al
        parts = []
        if is_vt:
            parts.append("vartime")
        if ty.align >= 2:
            parts.append(f"align({ty.align})")
        parts.append(format_type(b))
        return " ".join(parts)
    if isinstance(ty, PrimType):
        return f"vartime {ty.name}" if leading_vt else ty.name
    if isinstance(ty, IntType):
        pref = "vartime " if leading_vt else ""
        if ty.lo is None and ty.hi is None:
            return f"{pref}{ty.name}"
        lo_s = _format_bound(ty.lo) if ty.lo is not None else ""
        hi_s = _format_bound(ty.hi) if ty.hi is not None else ""
        dots = "..=" if ty.inclusive else ".."
        return f"{pref}{ty.name} in {lo_s}{dots}{hi_s}"
    if isinstance(ty, ArrayType):
        return f"[{format_expr(ty.length)}]{format_type(ty.elem, leading_vt=leading_vt)}"
    if isinstance(ty, SliceType):
        return f"[]{format_type(ty.elem, leading_vt=leading_vt)}"
    if isinstance(ty, RefType):
        inner = format_type(ty.inner, leading_vt=leading_vt)
        ext = f" ~> {format_type(ty.exit_type)}" if ty.exit_type is not None else ""
        if ty.mode == "ref":
            return f"{inner}{ext}"
        return f"{ty.mode} {inner}{ext}"
    if isinstance(ty, NamedType):
        pref = "vartime " if (leading_vt and ty.name == "usize") else ""
        if ty.idx_args:
            return f"{pref}{ty.name}[{', '.join(format_expr(a) for a in ty.idx_args)}]"
        return f"{pref}{ty.name}"
    if isinstance(ty, PredType):
        pref = "vartime " if leading_vt else ""
        return f"{pref}{{ {ty.var}: {format_type(ty.base)} | {format_expr(ty.pred)} }}"
    raise OclErr(f"cannot format type `{ty}`")


def format_param(name, ty):
    """Format a contract/function parameter `name: ty` canonically (`out x: T`, `mut x: T ~> U`, or `x: T`)."""
    if isinstance(ty, TypeRef) and isinstance(ty.base, RefType):
        rb = ty.base
        al = f" align({ty.align})" if ty.align >= 2 else ""
        inner = format_type(rb.inner, leading_vt=ty.trace)
        ext = f" ~> {format_type(rb.exit_type)}" if rb.exit_type is not None else ""
        if rb.mode == "ref":
            return f"{name}: {inner}{ext}{al}"
        return f"{rb.mode} {name}: {inner}{ext}{al}"
    return f"{name}: {format_type(ty)}"


_PREC = {
    "||": 1, "&&": 2,
    "==": 3, "!=": 3, "<": 3, "<=": 3, ">": 3, ">=": 3,
    "|": 4, "^": 5, "&": 6, "<<": 7, ">>": 7, ">>>": 7,
    "+": 8, "-": 8, "+%": 8, "-%": 8,
    "*": 9, "/": 9, "%": 9, "*%": 9,
}


def format_expr(expr, parent_prec=0):
    """Format an Ode 2.0 AST expression canonically with minimal deterministic parentheses."""
    if isinstance(expr, IntLit):
        return str(expr.value)
    if isinstance(expr, BoolLit):
        return "true" if expr.value else "false"
    if isinstance(expr, IdentExpr):
        return expr.name
    if isinstance(expr, OldExpr):
        return f"old({format_expr(expr.expr)})"
    if isinstance(expr, RefExpr):
        if expr.mode == "ref":
            return format_expr(expr.expr, 11)
        pfx = {"out": "out ", "mut": "mut "}[expr.mode]
        return f"{pfx}{format_expr(expr.expr, 11)}"
    if isinstance(expr, UnaryExpr):
        return f"{expr.op}{format_expr(expr.expr, 11)}"
    if isinstance(expr, BinExpr):
        p = _PREC.get(expr.op, 0)
        l = format_expr(expr.lhs, p)
        r = format_expr(expr.rhs, p + 1)
        s = f"{l} {expr.op} {r}"
        return f"({s})" if p < parent_prec else s
    if isinstance(expr, FieldExpr):
        return f"{format_expr(expr.base, 12)}.{expr.field}"
    if isinstance(expr, IndexExpr):
        return f"{format_expr(expr.base, 12)}[{format_expr(expr.idx)}]"
    if isinstance(expr, SliceExpr):
        lo = format_expr(expr.lo) if expr.lo is not None else ""
        hi = format_expr(expr.hi) if expr.hi is not None else ""
        return f"{format_expr(expr.base, 12)}[{lo}..{hi}]"
    if isinstance(expr, CallExpr):
        args = ", ".join(format_expr(a) for a in expr.args)
        return f"{format_expr(expr.callee, 12)}({args})"
    if isinstance(expr, IfExpr):
        c = format_expr(expr.cond)
        t = format_block_inline(expr.then_blk)
        if isinstance(expr.else_blk, IfExpr):
            s = f"if {c} {{ {t} }} else {format_expr(expr.else_blk)}"
        else:
            e = format_block_inline(expr.else_blk)
            s = f"if {c} {{ {t} }} else {{ {e} }}"
        return f"({s})" if parent_prec > 0 else s
    if isinstance(expr, CompExpr):
        return f"[{format_expr(expr.body)} for {expr.var} in {format_expr(expr.lo)}..{format_expr(expr.hi)}]"
    if isinstance(expr, ListExpr):
        return "[" + ", ".join(format_expr(x) for x in expr.elems) + "]"
    if isinstance(expr, WithExpr):
        ps = ", ".join(f"{format_expr(k)}: {format_expr(v)}" for k, v in expr.puts)
        s = f"{format_expr(expr.base, 11)} with [{ps}]"
        return f"({s})" if parent_prec >= 12 else s
    raise OclErr(f"cannot format expr `{expr}`")


def format_block_inline(blk):
    parts = []
    for st in blk.stmts:
        if isinstance(st, LetStmt):
            ty_s = f": {format_type(st.ty)}" if st.ty is not None else ""
            parts.append(f"let {st.name}{ty_s} = {format_expr(st.expr)}")
        elif isinstance(st, ExprStmt) and blk.tail_expr is None:
            parts.append(format_expr(st.expr))
    if blk.tail_expr is not None:
        parts.append(format_expr(blk.tail_expr))
    return "; ".join(parts)
