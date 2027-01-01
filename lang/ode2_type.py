#!/usr/bin/env python3
"""Ode 2.0 static type, refinement, capability, and contract-boundary `trace` pass (Layers 0-1).

Produces a `TypedModule` with resolved struct layouts, SoA metadata, contract obligations
and trace-clean parameter sets for `ode2_lower.py`.
The two readers check machine statements. For the meaning of an Ode contract the recipient
also relies on its translation to a statement, including the bounds on function results.
"""
from dataclasses import dataclass, field, fields, is_dataclass
from ode2_parse import (
    FileAst, ConstDecl, TypeDecl, StructDecl, SpecFnDecl, FnDecl, SHARED, call_targets, syntax_nodes, TypeRef, PrimType,
    IntType, ArrayType, SliceType, RefType, NamedType, PredType, Block, LetStmt, VarStmt, AssignStmt, ExprStmt, IfStmt,
    MatchStmt, ForStmt, WhileStmt, JoinStmt, ReturnStmt, TargetBlockStmt, IntLit, BoolLit, IdentExpr, UnaryExpr,
    BinExpr, CallExpr, IndexExpr, SliceExpr, FieldExpr, IfExpr, MatchExpr, CompExpr, ListExpr, WithExpr, StructLitExpr,
    RefExpr, OldExpr, rebuilt, renamed, contents_in, names_in,
)
from ode2_proto import eval_const_int


class Ode2TypeErr(ValueError):
    """Static type, refinement, capability, or trace-boundary error in Ode 2.0."""


INT_BITS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64}
INT_BYTES = {"u8": 1, "u16": 2, "u32": 4, "u64": 8}
VIEWS = ("u16", "u32", "u64", "u32x4", "u32x16")      # `b.u16(o)`: what lies at byte `o` of an array, read or written by one instruction


# --- What kind of value an expression has ---

LIT, NAT, BOOL = "literal", "nat", "bool"


def value_type(ty, consts=None):
    """What kind of value a declared type means: the width of an integer (8, 16, 32 or 64), "nat", "bool", or
    ("array", the type of an element, how many or None). (A list written out, `[x, y]` or `[f(i) for i in 0..n]`, has "list" for "array".)"""
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, PredType):
        return value_type(b.base, consts)
    if isinstance(b, RefType):
        return value_type(b.inner, consts)
    if isinstance(b, IntType):
        return INT_BITS[b.name]
    if isinstance(b, ArrayType):
        return ("array", value_type(b.elem, consts), eval_const_int(b.length, consts or {}))
    if isinstance(b, SliceType):
        return ("array", value_type(b.elem, consts), None)
    return b.name if isinstance(b, PrimType) and b.name in (NAT, BOOL) else None


def wider(a, b):
    """The type of an operation on two values: a literal or a `nat` takes the other's width."""
    if isinstance(a, int) and isinstance(b, int):
        return max(a, b)
    if isinstance(a, tuple) and isinstance(b, tuple):
        return ("list" if a[0] == b[0] == "list" else "array", wider(a[1], b[1]), a[2] if a[2] == b[2] else None)
    if isinstance(a, int) or b in (None, LIT):
        return a if a is not None else b
    return a if isinstance(a, tuple) else b


class Types:
    """The type of an expression, from the types of the names in it: `env` has (type, ...) for each."""

    def __init__(self, consts=None, const_types=None, fns=None):
        self.consts, self.const_types, self.fns = consts or {}, const_types or {}, fns or {}

    def type_of(self, e, env):
        if isinstance(e, IntLit):
            return LIT
        if isinstance(e, BoolLit):
            return BOOL
        if isinstance(e, IdentExpr):
            return env[e.name][0] if e.name in env else self.const_types.get(e.name, LIT)
        if isinstance(e, (OldExpr, RefExpr)):
            return self.type_of(e.expr, env)
        if isinstance(e, UnaryExpr):
            return BOOL if e.op == "!" else self.type_of(e.expr, env)
        if isinstance(e, BinExpr):
            if e.op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||"):
                return BOOL
            if e.op in ("<<", ">>"):
                return self.type_of(e.lhs, env)
            if e.op == ">>>":
                w = self.type_of(e.lhs, env)
                return 64 if w == 64 else 32 if w in (32, LIT) else None
            return wider(self.type_of(e.lhs, env), self.type_of(e.rhs, env))
        if isinstance(e, FieldExpr):
            return NAT if e.field == "len" else None
        if isinstance(e, IndexExpr):
            t = self.type_of(e.base, env)
            return t[1] if isinstance(t, tuple) else None
        if isinstance(e, SliceExpr):
            t = self.type_of(e.base, env)
            lo, hi = (eval_const_int(x, self.consts) if x is not None else None for x in (e.lo or IntLit(0), e.hi))
            return (t[0], t[1], hi - lo if lo is not None and hi is not None else None) if isinstance(t, tuple) else None
        if isinstance(e, WithExpr):
            t = self.type_of(e.base, env)
            for _, v in e.puts if isinstance(t, tuple) and isinstance(t[1], tuple) else ():     # (of arrays: they are all held alike)
                t = (t[0], wider(t[1], self.type_of(v, env)), t[2])
            return t
        if isinstance(e, CompExpr):
            lo, hi = eval_const_int(e.lo, self.consts), eval_const_int(e.hi, self.consts)
            return ("list", self.type_of(e.body, {**env, e.var: (NAT, "number", None, None)}), hi - lo if lo is not None and hi is not None else None)
        if isinstance(e, ListExpr):
            t = LIT
            for x in e.elems:
                t = wider(t, self.type_of(x, env))
            return ("list", t, len(e.elems))
        if isinstance(e, IfExpr):
            return wider(self.type_of(e.then_blk, env), self.type_of(e.else_blk, env))
        if isinstance(e, Block):
            env = dict(env)
            for st in e.stmts:
                if isinstance(st, LetStmt):
                    env[st.name] = (value_type(st.ty, self.consts) if st.ty else self.type_of(st.expr, env), None, None, None)
                elif e.tail_expr is None:
                    return self.type_of(st.expr, env)
            return self.type_of(e.tail_expr, env)
        if isinstance(e, CallExpr) and isinstance(e.callee, FieldExpr):
            return INT_BITS.get(e.callee.field)                         # `a.u32(i)`
        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
            nm = e.callee.name
            if nm in INT_BITS:
                return INT_BITS[nm]
            if nm == "select" and len(e.args) == 3:
                return wider(self.type_of(e.args[1], env), self.type_of(e.args[2], env))
            if nm in self.fns:
                return self.fns[nm][1]
            if nm in ("bytes_of", "le_bytes"):
                t, each = self.type_of(e.args[-1], env), 4 if nm == "bytes_of" else eval_const_int(e.args[0], self.consts)
                return ("array", 8, t[2] * each if isinstance(t, tuple) and None not in (t[2], each) else None)
            return {"bits": NAT, "words": ("array", 32, None)}.get(nm)
        return None


@dataclass
class FieldLayout:
    name: str
    ty: TypeRef
    offset: int
    size: int
    elem_bytes: int            # 1, 2, 4, or 8 for scalar fields


@dataclass
class StructLayout:
    name: str
    decl: StructDecl
    idx_params: list           # [IdxParam]
    fields: list               # [FieldLayout]
    field_map: dict            # name -> FieldLayout
    total_bytes: int
    align: int
    all_scalar: bool           # True if every field is bool or u8..u64
    all_trace: bool = False    # True if non-empty and every field is trace-authorized


@dataclass
class TypedModule:
    file_ast: FileAst
    consts: dict               # name -> int
    type_aliases: dict         # name -> TypeDecl
    structs: dict              # name -> StructLayout
    spec_fns: dict             # name -> SpecFnDecl
    fns: dict                  # name -> FnDecl
    fn_order: list             # [FnDecl]
    spec_order: list           # [SpecFnDecl]
    use_aliases: set           # {alias}
    fn_trace_params: dict      # fn_name -> [param_name_or_len]
    fn_local_types: dict       # fn_name -> {id(declaration): TypeRef}
    fn_trace_ret: dict = field(default_factory=dict)  # fn_name -> bool (`-> vartime ...`)


def resolve_type_alias(ty, aliases, consts, src, depth=0):
    if depth > 16:
        raise Ode2TypeErr(f"{src}: line {ty.line}: cyclic `type` alias expansion")
    if isinstance(ty, TypeRef):
        if isinstance(ty.base, NamedType) and ty.base.name in aliases:
            td = aliases[ty.base.name]
            if len(ty.base.idx_args) != len(td.idx_params):
                raise Ode2TypeErr(f"{src}: line {ty.line}: type `{td.name}` expects {len(td.idx_params)} index args, got {len(ty.base.idx_args)}")
            idx_env = {p.name: a for p, a in zip(td.idx_params, ty.base.idx_args)}
            expanded = renamed(td.ty, idx_env, {})
            merged = TypeRef(base=expanded.base, trace=(ty.trace or expanded.trace), align=(ty.align or expanded.align), line=ty.line)
            return resolve_type_alias(merged, aliases, consts, src, depth + 1)
        b = ty.base
        if isinstance(b, ArrayType):
            return TypeRef(base=ArrayType(elem=resolve_type_alias(b.elem, aliases, consts, src, depth + 1), length=b.length, line=b.line), trace=ty.trace, align=ty.align, line=ty.line)
        if isinstance(b, SliceType):
            return TypeRef(base=SliceType(elem=resolve_type_alias(b.elem, aliases, consts, src, depth + 1), line=b.line), trace=ty.trace, align=ty.align, line=ty.line)
        if isinstance(b, RefType):
            return TypeRef(
                base=RefType(
                    mode=b.mode,
                    inner=resolve_type_alias(b.inner, aliases, consts, src, depth + 1),
                    line=b.line,
                ),
                trace=ty.trace, align=ty.align, line=ty.line,
            )
    return ty


def type_byte_size(ty, structs, consts, src):
    """Return `(byte_size, natural_align, elem_bytes)` for any flat Data type."""
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, PrimType):
        if b.name == "bool": return 1, 1, 1
        if b.name == "u32x4": return 16, 16, 4
        if b.name == "u32x16": return 64, 64, 4
        if b.name == "nat":
            raise Ode2TypeErr(f"{src}: line {b.line}: `nat` is a specification-only type and has no machine byte size")
    if isinstance(b, IntType):
        sz = INT_BYTES[b.name]
        return sz, sz, sz
    if isinstance(b, PredType):
        return type_byte_size(b.base, structs, consts, src)
    if isinstance(b, ArrayType):
        n = eval_const_int(b.length, consts, src)
        if n is None or n <= 0:
            raise Ode2TypeErr(f"{src}: line {b.line}: array length must be a positive compile-time constant")
        esz, eal, eeb = type_byte_size(b.elem, structs, consts, src)
        return n * esz, max(eal, ty.align if isinstance(ty, TypeRef) else 0), eeb
    if isinstance(b, NamedType):
        if b.name not in structs:
            raise Ode2TypeErr(f"{src}: line {b.line}: unknown type `{b.name}`")
        sl = structs[b.name]
        return sl.total_bytes, sl.align, sl.align
    raise Ode2TypeErr(f"{src}: line {getattr(b, 'line', 1)}: type `{b}` does not have a fixed flat byte layout")


def _scalar_bounds(ty, consts, src):
    """Return `(lo, hi_excl)` integer bounds for a scalar type (`u8..u64`, `bool`, `{x: T | P}`), or None."""
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, PredType):
        b = b.base
    if isinstance(b, PrimType) and b.name == "bool":
        return (0, 2)
    if isinstance(b, IntType):
        lo = 0
        hi = 1 << INT_BITS[b.name]
        if b.lo is not None:
            v = eval_const_int(b.lo, consts, src)
            if v is not None:
                lo = max(lo, v)
        if b.hi is not None:
            v = eval_const_int(b.hi, consts, src)
            if v is not None:
                hi = min(hi, v + 1 if b.inclusive else v)
        return (lo, hi)
    return None


def contract_interval(ty, consts, site):
    """Normalize both endpoints before omitting the implicit word ceiling."""
    b = ty.base
    if isinstance(b, PrimType) and b.name == 'bool':
        return 0, 2
    if not isinstance(b, IntType) or b.name not in INT_BITS:
        raise Ode2TypeErr(f'{site}: the statement needs a scalar integer or bool, not a predicate or aggregate')
    for endpoint in (b.lo, b.hi):
        if endpoint is not None:
            n = eval_const_int(endpoint, consts, site)
            if n is None or n < 0:
                raise Ode2TypeErr(f'{site}: a range endpoint must be a nonnegative integer constant')
    lo, hi = _scalar_bounds(ty, consts, site)
    if lo >= hi:
        raise Ode2TypeErr(f'{site}: empty {b.name} interval: need {lo} <= value < {hi}')
    return lo, hi if hi < 1 << 64 else None


def check_element_type(ref, site):
    """A byte or word run does not record an interval for each element."""
    ty = ref.inner
    if ty is None:
        return
    b = ty.base
    while isinstance(b, (ArrayType, SliceType)):
        b = b.elem.base
        if (isinstance(b, PredType) or (isinstance(b, PrimType) and b.name == 'bool')
                or (isinstance(b, IntType) and (b.lo is not None or b.hi is not None))):
            raise Ode2TypeErr(f'{site}: the statement cannot represent a bound on each array or slice element')


def _has_mutable_cap(ty):
    b = ty.base if isinstance(ty, TypeRef) else ty
    return isinstance(b, RefType) and b.mode in ("out", "mut")


def _is_aggregate_type(ty, structs=None):
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, (ArrayType, SliceType)):
        return True
    if isinstance(b, NamedType) and structs and b.name in structs:
        return True
    return False


def _is_place_expr(e):
    if isinstance(e, IdentExpr):
        return True
    if isinstance(e, (FieldExpr, IndexExpr, SliceExpr)):
        return _is_place_expr(e.base)
    if isinstance(e, BinExpr) and e.op == "+":
        return _is_place_expr(e.lhs)
    return False


def _place_root_ident(e):
    cur = e
    while isinstance(cur, (FieldExpr, IndexExpr, SliceExpr)) or (isinstance(cur, BinExpr) and cur.op == "+"):
        cur = cur.lhs if isinstance(cur, BinExpr) else cur.base
    return cur.name if isinstance(cur, IdentExpr) else None


def _is_trace_type(ty, structs=None):
    if not isinstance(ty, TypeRef):
        return False
    if ty.trace:
        return True
    b = ty.base
    if isinstance(b, RefType):
        return _is_trace_type(b.inner, structs)
    if isinstance(b, (ArrayType, SliceType)):
        return _is_trace_type(b.elem, structs)
    if isinstance(b, NamedType) and structs and b.name in structs:
        return structs[b.name].all_trace
    return False


def _base_struct_name(ty):
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, RefType):
        return _base_struct_name(b.inner)
    if isinstance(b, NamedType):
        return b.name
    return None


def _check_old_usage(expr, mut_params, no_place, src):
    """Every `old(...)` names a `mut` parameter, and none stands here where `no_place` says why it must not."""
    for e in syntax_nodes(expr):
        if not isinstance(e, OldExpr):
            continue
        if no_place:
            raise Ode2TypeErr(f"{src}: line {e.line}: {no_place}")
        if not isinstance(e.expr, IdentExpr) or e.expr.name not in mut_params:
            raise Ode2TypeErr(f"{src}: line {e.line}: `old(...)` can only refer to a `mut` parameter, by its name")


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


def promised_part(e):
    """`(NAME, LO, HI)` for a settled clause `NAME[LO..HI] == E` about a part of an array, else None. Each end is a number, or where
    the length of the array is given with it, a number or an expression."""
    if isinstance(e, BinExpr) and e.op == "==" and isinstance(e.lhs, SliceExpr) and isinstance(e.lhs.base, IdentExpr) and e.lhs.lo is not None and e.lhs.hi is not None:
        lo, hi = (x.value if isinstance(x, IntLit) else x for x in (e.lhs.lo, e.lhs.hi))
        return e.lhs.base.name, lo, hi
    return None


def settle_array_parts(contracts, params, consts, src):
    """Put what `ensures` says of parts of arrays into its one form, in place.

    `NAME[LO..HI] == E` says what `HI - LO` elements of an `out` or `mut` parameter `NAME: [N]T` are. The
    clauses about one array, read from top to bottom, make up the whole array: each begins where the one
    before ends. Bounds become numbers, and a clause about all `N` elements becomes `NAME == E`."""
    written = {p.name: p.ty.base.inner.base for p in params if isinstance(p.ty.base, RefType) and p.ty.base.mode != "ref"}
    whole, parts = {}, {}   # NAME -> line; NAME -> (elements of the array, first one not spoken of yet, line)

    def settle(e):
        lhs = e.lhs if isinstance(e, BinExpr) and e.op == "==" else None
        if isinstance(lhs, IdentExpr) and lhs.name in written:
            whole.setdefault(lhs.name, e.line)
        if not (isinstance(lhs, SliceExpr) and isinstance(lhs.base, IdentExpr) and lhs.base.name in written):
            return e
        nm, arr = lhs.base.name, written[lhs.base.name]
        at_line = f"{src}: line {e.line}"
        if isinstance(arr, SliceType):                     # (its length is given: where two parts meet, the same is written)
            from ode2_acc import format_expr
            ends = (lhs.lo or IntLit(0, e.line), lhs.hi or FieldExpr(lhs.base, "len", e.line))
            lo, hi = (x if (v := eval_const_int(x, consts, src)) is None else IntLit(v, e.line) for x in ends)
            n, first, end, rhs = f"{nm}.len", format_expr(lo), format_expr(hi), e.rhs
            if first == "0" and end == n:
                whole.setdefault(nm, e.line)
                return BinExpr(op="==", lhs=lhs.base, rhs=rhs, line=e.line)
            _, at, _ = parts.get(nm, (n, "0", None))
            if first != at:
                raise Ode2TypeErr(f"{at_line}: `{nm}[{first}..{end}]` does not begin where the clause before it ends, at `{at}`; "
                                  "the clauses about an array make up all of it, in its order")
            parts[nm] = (n, end, e.line)
            if isinstance(rhs, SliceExpr) and rhs.lo is not None and rhs.hi is not None and (format_expr(rhs.lo), format_expr(rhs.hi)) == (first, end):
                rhs = CompExpr(IndexExpr(rhs.base, IdentExpr("k", e.line), e.line), "k", lo, hi, e.line)      # (the same elements, by their numbers)
            return BinExpr(op="==", lhs=SliceExpr(base=lhs.base, lo=lo, hi=hi, line=lhs.line), rhs=rhs, line=e.line)
        if not (isinstance(arr, ArrayType) and isinstance(arr.elem.base, IntType) and arr.elem.base.name in INT_BYTES):
            raise Ode2TypeErr(f"{at_line}: `{nm}` is promised in parts, and only an array of numbers can be; "
                              f"promise it whole (`ensures {nm} == ...`)")
        n = eval_const_int(arr.length, consts, src)
        lo = 0 if lhs.lo is None else eval_const_int(lhs.lo, consts, src)
        hi = n if lhs.hi is None else eval_const_int(lhs.hi, consts, src)
        if n is None or lo is None or hi is None:
            raise Ode2TypeErr(f"{at_line}: `ensures {nm}[LO..HI] == ...` needs constant bounds")
        if not 0 <= lo < hi <= n:
            raise Ode2TypeErr(f"{at_line}: `{nm}[{lo}..{hi}]` is not a part of `{nm}`, whose elements are 0..{n}")
        if (lo, hi) == (0, n):
            whole.setdefault(nm, e.line)
            return BinExpr(op="==", lhs=lhs.base, rhs=e.rhs, line=e.line)
        _, at, before = parts.get(nm, (n, 0, None))
        if lo > at:
            raise Ode2TypeErr(f"{at_line}: no clause before this one speaks of the elements {at}..{lo} of `{nm}`; "
                              "the clauses about an array make up all of it, in its order")
        if lo < at:
            raise Ode2TypeErr(f"{at_line}: the elements {lo}..{min(at, hi)} of `{nm}` are promised twice (see line {before}); "
                              "each clause about an array begins where the one before ends")
        parts[nm] = (n, hi, e.line)
        return BinExpr(op="==", lhs=SliceExpr(base=lhs.base, lo=IntLit(lo, e.line), hi=IntLit(hi, e.line), line=lhs.line), rhs=e.rhs, line=e.line)

    for cl in contracts:
        if cl.kind == "ensures":
            items = []
            for e in cl.items:
                each = split_conj_clauses([e])
                settled = [settle(x) for x in each]
                items += [e] if all(a is b for a, b in zip(each, settled)) else settled
            cl.items = items
    for nm, (n, at, line) in parts.items():
        if nm in whole:
            raise Ode2TypeErr(f"{src}: line {max(line, whole[nm])}: `{nm}` is promised whole (line {whole[nm]}) and in parts "
                              f"(line {line}); keep one of the two")
        if at != n:
            raise Ode2TypeErr(f"{src}: line {line}: no clause speaks of the elements {at}..{n} of `{nm}`; "
                              "the clauses about an array make up all of it")


def _check_promised_size(e, params, spec_fns, structs, consts, src):
    """`ensures NAME == f(...)`: the definition gives as many bytes as the array or record `NAME` (or the part) has."""
    if not (isinstance(e, BinExpr) and e.op == "==" and isinstance(e.rhs, CallExpr) and isinstance(e.rhs.callee, IdentExpr)):
        return
    spec, part = spec_fns.get(e.rhs.callee.name), promised_part(e)
    if part and not all(isinstance(x, int) for x in part[1:]):
        return
    nm = part[0] if part else getattr(e.lhs, "name", None)
    if spec is None or nm not in params or not isinstance(params[nm].base, RefType):
        return
    try:
        have = INT_BYTES[params[nm].base.inner.base.elem.base.name] * (part[2] - part[1]) if part else type_byte_size(params[nm].base.inner, structs, consts, src)[0]
        gives, _, unit = type_byte_size(spec.ret_ty, structs, consts, src)
    except Ode2TypeErr:
        return   # a length only the caller knows, or no fixed size
    if have != gives:
        k, unit = (4, "words") if unit == 4 and have % 4 == 0 else (1, "bytes")
        what = f"{nm}[{part[1]}..{part[2]}]" if part else nm
        raise Ode2TypeErr(f"{src}: line {e.line}: `{what}` has {have // k} {unit}, and `{spec.name}` gives {gives // k}")


def _given_lengths(env_types):
    """The arrays whose length is given with them."""
    return {nm for nm, ty in env_types.items() if isinstance(ty.base, RefType) and isinstance(ty.base.inner.base, SliceType)}


def _types_of(spec_fns, consts):
    """The types of expressions that use these definitions."""
    return Types(consts, None, {n: ([value_type(p.ty, consts) for p in d.params], value_type(d.ret_ty, consts)) for n, d in spec_fns.items()})


def _check_given_arrays(e, env, types, src):
    """A definition that takes an array of `u32` is given one: its elements are not the bytes of an array of `u8`. `env` has (type, ...) for each name."""
    if isinstance(e, (list, tuple)):
        for x in e:
            _check_given_arrays(x, env, types, src)
        return
    if isinstance(e, CompExpr):
        _check_given_arrays([e.lo, e.hi], env, types, src)
        return _check_given_arrays(e.body, {**env, e.var: (NAT, None)}, types, src)
    if isinstance(e, Block):
        for st in e.stmts:
            _check_given_arrays(st, env, types, src)
            if isinstance(st, LetStmt):
                env = {**env, st.name: (value_type(st.ty, types.consts) if st.ty else types.type_of(st.expr, env), None)}
        return _check_given_arrays(e.tail_expr, env, types, src)
    if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name in types.fns:
        for a, want in zip(e.args, types.fns[e.callee.name][0]):
            have = types.type_of(a, env)
            if all(isinstance(t, tuple) and t[0] == "array" and isinstance(t[1], int) for t in (have, want)) and have[1] != want[1]:
                from ode2_acc import format_expr
                x = format_expr(a)
                more = f" (its bytes are `le_bytes({have[1] // 8}, {x})`)" if want[1] == 8 else f" (its words are `words({x})`)" if (have[1], want[1]) == (8, 32) and have[2] and have[2] % 4 == 0 else ""
                raise Ode2TypeErr(f"{src}: line {e.line}: `{e.callee.name}` takes an array of `u{want[1]}`, and `{x}` is an array of `u{have[1]}`{more}")
    if is_dataclass(e):
        _check_given_arrays([getattr(e, x.name) for x in fields(e)], env, types, src)


def _check_mut_requires_old(e, mut_params, where, src, bound=frozenset()):
    """A `mut` parameter `m` is `old(m)` here (`where`), and not `m` alone: but for `m.len` of an array (`mut_params[m]`)."""
    if isinstance(e, Block):
        e = [*e.stmts, e.tail_expr]
    if isinstance(e, IdentExpr):
        if e.name in mut_params and e.name not in bound:
            raise Ode2TypeErr(f"{src}: line {e.line}: write `old({e.name})` to refer to the entry contents of `mut` parameter `{e.name}` {where}")
    elif isinstance(e, (list, tuple)):
        for x in e:
            _check_mut_requires_old(x, mut_params, where, src, bound)
            bound = bound | {x.name} if isinstance(x, LetStmt) else bound
    elif isinstance(e, CompExpr):
        _check_mut_requires_old([e.lo, e.hi], mut_params, where, src, bound)
        _check_mut_requires_old(e.body, mut_params, where, src, bound | {e.var})
    elif is_dataclass(e) and not isinstance(e, OldExpr) and not (isinstance(e, FieldExpr) and e.field == "len" and mut_params.get(getattr(e.base, "name", None))):
        _check_mut_requires_old([getattr(e, x.name) for x in fields(e)], mut_params, where, src, bound)


def _first_real_call(expr):
    """Return the callee name of the first real runtime function call inside `expr`, or None."""
    if expr is None:
        return None
    if isinstance(expr, CallExpr):
        if isinstance(expr.callee, IdentExpr) and expr.callee.name in ("select", "u8", "u16", "u32", "u64", "bool", "nat"):
            for a in expr.args:
                hit = _first_real_call(a)
                if hit is not None:
                    return hit
            return None
        if isinstance(expr.callee, FieldExpr) and expr.callee.field in VIEWS:
            hit = _first_real_call(expr.callee.base)
            if hit is not None:
                return hit
            for a in expr.args:
                hit = _first_real_call(a)
                if hit is not None:
                    return hit
            return None
        if isinstance(expr.callee, IdentExpr):
            return expr.callee.name
        if isinstance(expr.callee, FieldExpr):
            return expr.callee.field
        return "<call>"
    if isinstance(expr, BinExpr):
        return _first_real_call(expr.lhs) or _first_real_call(expr.rhs)
    if isinstance(expr, UnaryExpr):
        return _first_real_call(expr.expr)
    if isinstance(expr, IndexExpr):
        return _first_real_call(expr.base) or _first_real_call(expr.idx)
    if isinstance(expr, FieldExpr):
        return _first_real_call(expr.base)
    return None


def _oblivious_names(expr, clean_vars, structs, fn_trace_ret):
    """Collect variable names inside `expr` that are not trace-authorized (for clear diagnostics)."""
    out = []
    def walk(e):
        if e is None or isinstance(e, (IntLit, BoolLit)):
            return
        if isinstance(e, IdentExpr):
            if e.name not in clean_vars and e.name not in out:
                out.append(e.name)
            return
        if isinstance(e, UnaryExpr):
            walk(e.expr); return
        if isinstance(e, RefExpr):
            if e.mode != "out":
                walk(e.expr)
            return
        if isinstance(e, BinExpr):
            walk(e.lhs); walk(e.rhs); return
        if isinstance(e, FieldExpr):
            if e.field not in ("len", "start"):
                walk(e.base)
            return
        if isinstance(e, IndexExpr):
            walk(e.base); walk(e.idx); return
        if isinstance(e, SliceExpr):
            walk(e.base); walk(e.lo); walk(e.hi); return
        if isinstance(e, CallExpr):
            if isinstance(e.callee, FieldExpr) and e.callee.field in VIEWS:
                walk(e.callee.base)
            for a in e.args:
                if isinstance(a, RefExpr) and a.mode == "out":
                    continue
                walk(a)
            return
        if isinstance(e, ListExpr):
            for x in e.elems: walk(x)
        if isinstance(e, WithExpr):
            walk(e.base)
            for k, v in e.puts: walk(k); walk(v)
    walk(expr)
    return out


def _idx_key(idx_expr, consts=None):
    if isinstance(idx_expr, IntLit):
        return ("c", idx_expr.value)
    if isinstance(idx_expr, IdentExpr):
        if consts and idx_expr.name in consts:
            return ("c", consts[idx_expr.name])
        return ("s", idx_expr.name)
    if isinstance(idx_expr, BinExpr):
        lk = _idx_key(idx_expr.lhs, consts)
        rk = _idx_key(idx_expr.rhs, consts)
        if lk[0] == "c" and rk[0] == "c":
            if idx_expr.op == "+": return ("c", lk[1] + rk[1])
            if idx_expr.op == "-": return ("c", lk[1] - rk[1])
            if idx_expr.op == "*": return ("c", lk[1] * rk[1])
        return ("s", f"({lk[1]}{idx_expr.op}{rk[1]})")
    return ("u", None)


def _mut_slot_clean(nm, key, clean_vars, mut_writes):
    """Per-byte advisory cleanliness lookup for `mut [N]u8` matching Core.lean:mutCleanAt."""
    entries = mut_writes.get(nm) if mut_writes is not None else None
    if entries is None:
        return nm in clean_vars
    for ek, ecl in entries:
        if key[0] != "u" and ek == key:
            return ecl
        if key[0] == "c" and ek[0] == "c" and key[1] != ek[1]:
            continue
        if not ecl:
            return False
    return nm in clean_vars


def _expr_is_trace_clean(expr, clean_vars, structs, fn_trace_ret, mut_writes=None, consts=None, env_types=None):
    """Conservative local `vartime` check for boundary diagnostics."""
    if expr is None or isinstance(expr, (IntLit, BoolLit)):
        return True
    if isinstance(expr, IdentExpr):
        if mut_writes is not None and expr.name in mut_writes:
            return expr.name in clean_vars and all(cl for _, cl in mut_writes[expr.name])
        return expr.name in clean_vars
    if isinstance(expr, UnaryExpr):
        return _expr_is_trace_clean(expr.expr, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
    if isinstance(expr, RefExpr):
        if expr.mode == "out":
            return True
        return _expr_is_trace_clean(expr.expr, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
    if isinstance(expr, BinExpr):
        return (
            _expr_is_trace_clean(expr.lhs, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
            and _expr_is_trace_clean(expr.rhs, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
        )
    if isinstance(expr, FieldExpr):
        if env_types is not None and structs:
            bt = _infer_expr_type(expr.base, env_types, type("_M", (), {"structs": structs, "fns": {}, "spec_fns": {}})())
            sn = _base_struct_name(bt)
            if sn and sn in structs and expr.field in structs[sn].field_map:
                return _expr_is_trace_clean(expr.base, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
        if expr.field in ("len", "start"):
            return True
        return _expr_is_trace_clean(expr.base, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
    if isinstance(expr, IndexExpr):
        if not _expr_is_trace_clean(expr.idx, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types):
            return False
        if mut_writes is not None and isinstance(expr.base, IdentExpr) and expr.base.name in mut_writes:
            return _mut_slot_clean(expr.base.name, _idx_key(expr.idx, consts), clean_vars, mut_writes)
        return _expr_is_trace_clean(expr.base, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
    if isinstance(expr, SliceExpr):
        return (
            _expr_is_trace_clean(expr.base, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
            and _expr_is_trace_clean(expr.lo, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
            and _expr_is_trace_clean(expr.hi, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
        )
    if isinstance(expr, CallExpr):
        if isinstance(expr.callee, FieldExpr) and expr.callee.field in VIEWS:
            if not all(_expr_is_trace_clean(a, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types) for a in expr.args):
                return False
            if (
                mut_writes is not None
                and expr.callee.field in INT_BYTES
                and len(expr.args) == 1
                and isinstance(expr.callee.base, IdentExpr)
                and expr.callee.base.name in mut_writes
            ):
                width = INT_BYTES[expr.callee.field]
                ok = _idx_key(expr.args[0], consts)
                if ok[0] == "c":
                    return all(_mut_slot_clean(expr.callee.base.name, ("c", ok[1] + b), clean_vars, mut_writes) for b in range(width))
                return _mut_slot_clean(expr.callee.base.name, ok, clean_vars, mut_writes)
            return _expr_is_trace_clean(expr.callee.base, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
        if isinstance(expr.callee, IdentExpr) and isinstance(fn_trace_ret, dict) and fn_trace_ret.get(expr.callee.name):
            return True
        return all(
            _expr_is_trace_clean(a, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
            for a in expr.args
            if not (isinstance(a, RefExpr) and a.mode == "out")
        )
    if isinstance(expr, ListExpr):
        return all(_expr_is_trace_clean(e, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types) for e in expr.elems)
    if isinstance(expr, WithExpr):
        return (
            _expr_is_trace_clean(expr.base, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
            and all(
                _expr_is_trace_clean(k, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
                and _expr_is_trace_clean(v, clean_vars, structs, fn_trace_ret, mut_writes, consts, env_types)
                for k, v in expr.puts
            )
        )
    return False


def _narrow_from_cond(cond, bounds, consts, src):
    """Extract `(then_bounds, else_bounds)` from `x < K`, `x <= K`, `x == K`."""
    t_b = dict(bounds)
    e_b = dict(bounds)
    if isinstance(cond, BinExpr) and isinstance(cond.lhs, IdentExpr):
        v = eval_const_int(cond.rhs, consts, src)
        if v is not None:
            nm = cond.lhs.name
            cur_lo, cur_hi = bounds.get(nm, (0, 1 << 64))
            if cond.op == "<":
                t_b[nm] = (cur_lo, min(cur_hi, v))
                e_b[nm] = (max(cur_lo, v), cur_hi)
            elif cond.op == "<=":
                t_b[nm] = (cur_lo, min(cur_hi, v + 1))
                e_b[nm] = (max(cur_lo, v + 1), cur_hi)
            elif cond.op == "==":
                t_b[nm] = (v, v + 1)
    return t_b, e_b


def _expr_bounds(expr, env_types, bounds, consts, src):
    if isinstance(expr, IntLit):
        return (expr.value, expr.value + 1)
    if isinstance(expr, BoolLit):
        return (0, 2)
    if isinstance(expr, IdentExpr):
        if expr.name in bounds:
            return bounds[expr.name]
        if expr.name in consts:
            c = consts[expr.name]
            return (c, c + 1)
        if expr.name in env_types:
            return _scalar_bounds(env_types[expr.name], consts, src)
    if isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr):
        nm = expr.callee.name
        if nm in INT_BITS:
            return (0, 1 << INT_BITS[nm])
    if isinstance(expr, BinExpr) and expr.op == "&":
        r = eval_const_int(expr.rhs, consts, src)
        if r is not None and r >= 0:
            return (0, r + 1)
    return None


def _check_no_silent_narrow(dst_ty, expr, env_types, bounds, consts, src, line, what):
    b = dst_ty.base if isinstance(dst_ty, TypeRef) else dst_ty
    if isinstance(b, PredType):
        b = b.base
    if not isinstance(b, IntType) or b.name == "u64":
        return
    dst_max = 1 << INT_BITS[b.name]
    eb = _expr_bounds(expr, env_types, bounds, consts, src)
    if eb is not None and eb[1] > dst_max:
        if isinstance(expr, IdentExpr) and expr.name in env_types:
            sb = env_types[expr.name].base
            if isinstance(sb, IntType) and INT_BITS[sb.name] > INT_BITS[b.name]:
                raise Ode2TypeErr(
                    f"{src}: line {line}: cannot silently narrow `{sb.name}` to `{b.name}` in {what}; "
                    f"write `{b.name}({expr.name})` explicitly or narrow `{expr.name}` under `if {expr.name} < {dst_max}`"
                )


def _in_words(mode):
    return "read-only" if mode == "ref" else f"`{mode}`"


def _fn_shared_pairs(fn):
    """Pairs `(a, b)` of parameter names that `fn`'s `requires` lets share bytes (`same_or_disjoint` or `may_overlap`)."""
    pairs = set()
    if fn is None:
        return pairs
    for cl in fn.contracts:
        if cl.kind != "requires":
            continue
        for e in split_conj_clauses(cl.items):
            if (isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name in SHARED
                    and len(e.args) == 2 and all(isinstance(x, IdentExpr) for x in e.args)):
                a, b = e.args[0].name, e.args[1].name
                pairs.add((a, b)); pairs.add((b, a))
    return pairs


def _check_call_aliasing(call, src, cal=None):
    shared = _fn_shared_pairs(cal)
    seen = {}
    for idx, a in enumerate(call.args):
        if isinstance(a, RefExpr):
            is_sl = isinstance(a.expr, SliceExpr)
            root = a.expr
            while isinstance(root, (FieldExpr, IndexExpr, SliceExpr)):
                root = root.base
            if isinstance(root, IdentExpr):
                nm = root.name
                fp = cal.params[idx].name if cal is not None and idx < len(cal.params) else None
                prev = seen.get(nm)
                if prev is not None:
                    prev_mode, prev_fp, prev_sl = prev
                    ok_shared = fp is not None and prev_fp is not None and (prev_fp, fp) in shared
                    ok_sub = is_sl and prev_sl and ((prev_mode == "ref") != (a.mode == "ref"))
                    if (prev_mode in ("out", "mut") or a.mode in ("out", "mut")) and not ok_shared and not ok_sub:
                        raise Ode2TypeErr(
                            f"{src}: line {call.line}: capability aliasing violation on `{nm}` "
                            f"(given to the same call as {_in_words(prev_mode)} and as {_in_words(a.mode)})"
                        )
                seen[nm] = (a.mode, fp, is_sl)


def _infer_expr_type(expr, env_types, tm):
    if isinstance(expr, BoolLit):
        return TypeRef(base=PrimType("bool", expr.line), trace=True, line=expr.line)
    if isinstance(expr, IntLit):
        return TypeRef(base=IntType("u64", line=expr.line), trace=True, line=expr.line)
    if isinstance(expr, IdentExpr):
        return env_types.get(expr.name)
    if isinstance(expr, FieldExpr):
        sn = _base_struct_name(_infer_expr_type(expr.base, env_types, tm))
        if sn and sn in tm.structs and expr.field in tm.structs[sn].field_map:
            return tm.structs[sn].field_map[expr.field].ty
        if expr.field in ("len", "start"):           # (of an array: how many elements it has, and its address)
            return TypeRef(base=IntType("u64", line=expr.line), trace=True, line=expr.line)
    if isinstance(expr, IndexExpr):
        bt = _infer_expr_type(expr.base, env_types, tm)
        if bt is not None:
            inner = bt.base.inner.base if isinstance(bt.base, RefType) else bt.base
            if isinstance(inner, (ArrayType, SliceType)):
                return inner.elem
    if isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr):
        nm = expr.callee.name
        if nm in INT_BITS:
            return TypeRef(base=IntType(nm, line=expr.line), line=expr.line)
        if nm in tm.fns and tm.fns[nm].ret is not None:
            return tm.fns[nm].ret
        if nm in tm.spec_fns:
            return tm.spec_fns[nm].ret_ty
    if isinstance(expr, UnaryExpr) and expr.op == "!":
        return TypeRef(base=PrimType("bool", expr.line), line=expr.line)
    if isinstance(expr, BinExpr) and expr.op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||"):
        return TypeRef(base=PrimType("bool", expr.line), line=expr.line)
    if isinstance(expr, (SliceExpr, CompExpr, ListExpr)):
        return TypeRef(base=SliceType(elem=TypeRef(base=IntType("u8", line=expr.line), line=expr.line), line=expr.line), line=expr.line)
    if isinstance(expr, WithExpr):
        return _infer_expr_type(expr.base, env_types, tm)
    if isinstance(expr, StructLitExpr):
        return TypeRef(base=NamedType(name=expr.name, idx_args=[], line=expr.line), line=expr.line)
    return None


def _desugar_matches_in_module(tm, src):
    """Validate and desugar all `MatchStmt` / `MatchExpr` nodes into exact `IfStmt` / `IfExpr` trees."""

    def _scrutinee_max_val(node, env, in_spec, fsrc):
        sc = node.scrutinee
        if not isinstance(sc, IdentExpr):
            raise Ode2TypeErr(f"{fsrc}: line {node.line}: `case` takes the name of a local or a parameter (bind a computed value with `let` first)")
        if sc.name not in env:
            if sc.name in tm.consts:
                raise Ode2TypeErr(f"{fsrc}: line {node.line}: `case {sc.name}`: `{sc.name}` is a constant; `case` takes the name of a local or a parameter")
            raise Ode2TypeErr(f"{fsrc}: line {node.line}: `case {sc.name}`: unknown name `{sc.name}`")
        sty = env[sc.name]
        b = sty.base if isinstance(sty, TypeRef) else sty
        if isinstance(b, PredType):
            b = b.base
        if isinstance(b, IntType) and b.name in INT_BITS:
            return sc.name, b.name, 1 << INT_BITS[b.name]
        if in_spec and isinstance(b, PrimType) and b.name == "nat":
            return sc.name, "nat", None
        raise Ode2TypeErr(f"{fsrc}: line {node.line}: `case {sc.name}`: `{sc.name}` must have an integer type")

    def _validate_patterns(node, env, max_val, ty_name, fsrc):
        if len(node.arms) < 2 or node.arms[-1].pats:
            raise Ode2TypeErr(f"{fsrc}: line {node.line}: `case` needs at least one constant arm and a final `else {{ ... }}`")
        seen = {}
        for arm in node.arms[:-1]:
            if not arm.pats:
                raise Ode2TypeErr(f"{fsrc}: line {arm.line}: `else {{ ... }}` comes last in `case`")
            for pat in arm.pats:
                if isinstance(pat, IdentExpr):
                    if pat.name in env:
                        raise Ode2TypeErr(f"{fsrc}: line {pat.line}: `case` label `{pat.name}` is a local variable; a label is an integer or the name of a constant")
                    if pat.name not in tm.consts:
                        raise Ode2TypeErr(f"{fsrc}: line {pat.line}: unknown constant `{pat.name}` in a `case` label")
                    val = tm.consts[pat.name]
                elif isinstance(pat, IntLit):
                    val = pat.value
                else:
                    raise Ode2TypeErr(f"{fsrc}: line {arm.line}: a `case` label is an integer or the name of a constant")
                if val < 0:
                    raise Ode2TypeErr(f"{fsrc}: line {pat.line}: `case` label {val} is negative")
                if max_val is not None and val >= max_val:
                    raise Ode2TypeErr(f"{fsrc}: line {pat.line}: `case` label {val} does not fit in `{ty_name}`")
                if val in seen:
                    raise Ode2TypeErr(f"{fsrc}: line {pat.line}: `case` label {val} is used twice (first on line {seen[val]})")
                seen[val] = pat.line

    def _arm_cond(sc_name, pats):
        cond = None
        for p in pats:
            eq = BinExpr(op="==", lhs=IdentExpr(name=sc_name, line=p.line), rhs=p, line=p.line)
            cond = eq if cond is None else BinExpr(op="||", lhs=cond, rhs=eq, line=p.line)
        return cond

    def _as_block(body, line):
        return body if isinstance(body, Block) else Block(stmts=[], tail_expr=body, line=line)

    def _rw_expr(e, env, in_spec, fsrc):
        if e is None:
            return None
        if isinstance(e, MatchExpr):
            sc_name, ty_name, max_val = _scrutinee_max_val(e, env, in_spec, fsrc)
            _validate_patterns(e, env, max_val, ty_name, fsrc)
            def_arm = e.arms[-1]
            def_body = _rw_block(def_arm.body, env, in_spec, fsrc) if isinstance(def_arm.body, Block) else _rw_expr(def_arm.body, env, in_spec, fsrc)
            acc = _as_block(def_body, def_arm.line)
            for arm in reversed(e.arms[:-1]):
                body = _rw_block(arm.body, env, in_spec, fsrc) if isinstance(arm.body, Block) else _rw_expr(arm.body, env, in_spec, fsrc)
                acc = IfExpr(cond=_arm_cond(sc_name, arm.pats), then_blk=_as_block(body, arm.line), else_blk=acc, line=arm.line)
            return acc
        if isinstance(e, Block):
            return _rw_block(e, env, in_spec, fsrc)
        def bind(env, name, node):
            ty = PrimType("nat", node.line) if in_spec else IntType("u64", node.line)
            return {**env, name: TypeRef(base=ty, line=node.line)}
        return rebuilt(e, lambda x, sub: _rw_expr(x, sub, in_spec, fsrc), env, bind)

    def _rw_stmt(st, env, in_spec, fsrc):
        if isinstance(st, MatchStmt):
            sc_name, ty_name, max_val = _scrutinee_max_val(st, env, in_spec, fsrc)
            _validate_patterns(st, env, max_val, ty_name, fsrc)
            acc = _rw_block(st.arms[-1].body, env, in_spec, fsrc)
            for arm in reversed(st.arms[:-1]):
                acc = IfStmt(cond=_arm_cond(sc_name, arm.pats), then_blk=_rw_block(arm.body, env, in_spec, fsrc), else_blk=acc, line=arm.line)
            return acc
        if isinstance(st, ForStmt):
            st.lo = _rw_expr(st.lo, env, in_spec, fsrc)
            st.hi = _rw_expr(st.hi, env, in_spec, fsrc)
            sub = {**env, st.var: TypeRef(base=IntType("u64", line=st.line), line=st.line)}
            st.invariants = [_rw_expr(x, sub, True, fsrc) for x in st.invariants]
            st.decreases = _rw_expr(st.decreases, sub, True, fsrc)
            st.body = _rw_block(st.body, sub, in_spec, fsrc)
            return st
        if isinstance(st, WhileStmt):
            st.cond = _rw_expr(st.cond, env, in_spec, fsrc)
            st.invariants = [_rw_expr(x, env, True, fsrc) for x in st.invariants]
            st.decreases = _rw_expr(st.decreases, env, True, fsrc)
            st.body = _rw_block(st.body, env, in_spec, fsrc)
            return st
        if isinstance(st, JoinStmt):
            st.invariants = [_rw_expr(x, env, True, fsrc) for x in st.invariants]
            return st
        if isinstance(st, Block):
            return _rw_block(st, env, in_spec, fsrc)
        return rebuilt(st, lambda x, sub: _rw_stmt(x, sub, in_spec, fsrc) if isinstance(x, (IfStmt, MatchStmt, Block)) else _rw_expr(x, sub, in_spec, fsrc), env, lambda env, _n, _nd: env)

    def _rw_block(blk, env, in_spec, fsrc):
        cur = dict(env)
        new_stmts = []
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                st.expr = _rw_expr(st.expr, cur, in_spec, fsrc)
                if st.ty is not None:
                    rty = resolve_type_alias(st.ty, tm.type_aliases, tm.consts, fsrc)
                    st.ty = rty
                else:
                    rty = _infer_expr_type(st.expr, cur, tm)
                    if rty is None:
                        rty = TypeRef(base=PrimType("nat", st.line), line=st.line) if in_spec else TypeRef(base=IntType("u64", line=st.line), line=st.line)
                cur[st.name] = rty
                new_stmts.append(st)
            elif isinstance(st, VarStmt):
                st.init = _rw_expr(st.init, cur, in_spec, fsrc)
                rty = resolve_type_alias(st.ty, tm.type_aliases, tm.consts, fsrc)
                st.ty = rty
                cur[st.name] = rty
                new_stmts.append(st)
            else:
                new_stmts.append(_rw_stmt(st, cur, in_spec, fsrc))
        blk.stmts = new_stmts
        if blk.tail_expr is not None:
            blk.tail_expr = _rw_expr(blk.tail_expr, cur, in_spec, fsrc)
        return blk

    for sf in tm.spec_order:
        senv = {p.name: p.ty for p in sf.params}
        ssrc = getattr(sf, "_src", src)
        sf.decreases = _rw_expr(sf.decreases, senv, True, ssrc)
        sf.body = _rw_block(sf.body, senv, True, ssrc)
    for fn in tm.fn_order:
        fenv = {p.name: p.ty for p in fn.params}
        fsrc = getattr(fn, "_src", src)
        cenv = dict(fenv)
        if fn.ret is not None:
            cenv["result"] = fn.ret
        for cl in fn.contracts:
            if cl.kind in ("requires", "ensures", "reveal", "decreases"):
                cl.items = [_rw_expr(e, cenv if cl.kind == "ensures" else fenv, True, fsrc) for e in cl.items]
        if fn.body is not None:
            fn.body = _rw_block(fn.body, fenv, False, fsrc)


class _CodeTypes(Types):
    """The types of values in the code: a name has (its type, its declared type)."""

    def __init__(self, tm):
        fns = {nm: ([value_type(p.ty, tm.consts) for p in f.params], value_type(f.ret, tm.consts) if f.ret else None) for nm, f in tm.fns.items()}
        types = {it.name: value_type(it.ty, tm.consts) for it in tm.file_ast.items if isinstance(it, ConstDecl) and it.ty}
        super().__init__(tm.consts, types, fns)
        self.tm = tm

    def type_of(self, e, env):
        if isinstance(e, CallExpr) and isinstance(e.callee, FieldExpr):
            return INT_BITS.get(e.callee.field)       # `a.u32(i)`
        if isinstance(e, FieldExpr):
            types = {nm: t[1] for nm, t in env.items()}
            if e.field != "len" or _base_struct_name(_infer_expr_type(e.base, types, self.tm)) is not None:
                ty = _infer_expr_type(e, types, self.tm)
                return value_type(ty, self.consts) if ty is not None else None
        return super().type_of(e, env)


def _check_spec_rotates(tm, src):
    """Refuse `>>>` on non-`u32`/`u64` operands in contracts and `spec fn` bodies."""
    from ode2_acc import format_expr
    sfns = {sf.name: ([value_type(p.ty, tm.consts) for p in sf.params], value_type(sf.ret_ty, tm.consts)) for sf in tm.spec_order}
    ctypes = {it.name: value_type(it.ty, tm.consts) for it in tm.file_ast.items if isinstance(it, ConstDecl) and it.ty}
    types = Types(tm.consts, ctypes, sfns)

    def walk(e, env, fsrc):
        if e is None:
            return
        if isinstance(e, BinExpr):
            if e.op == ">>>":
                w = types.type_of(e.lhs, env)
                if w not in (32, 64, LIT):
                    kind = f"`u{w}`" if isinstance(w, int) else f"`{w}`" if w else "not a `u32` or `u64`"
                    raise Ode2TypeErr(f"{fsrc}: line {e.line}: `{format_expr(e)}` turns 32 or 64 bits, and `{format_expr(e.lhs)}` is {kind}; "
                                      f"write `u32({format_expr(e.lhs)}) >>> {format_expr(e.rhs)}` or `u64({format_expr(e.lhs)}) >>> {format_expr(e.rhs)}`")
            walk(e.lhs, env, fsrc)
            walk(e.rhs, env, fsrc)
        elif isinstance(e, (UnaryExpr, OldExpr, RefExpr)):
            walk(e.expr, env, fsrc)
        elif isinstance(e, CallExpr):
            for a in e.args:
                walk(a, env, fsrc)
        elif isinstance(e, IndexExpr):
            walk(e.base, env, fsrc); walk(e.idx, env, fsrc)
        elif isinstance(e, SliceExpr):
            walk(e.base, env, fsrc); walk(e.lo, env, fsrc); walk(e.hi, env, fsrc)
        elif isinstance(e, FieldExpr):
            walk(e.base, env, fsrc)
        elif isinstance(e, IfExpr):
            walk(e.cond, env, fsrc); walk(e.then_blk, env, fsrc); walk(e.else_blk, env, fsrc)
        elif isinstance(e, CompExpr):
            walk(e.lo, env, fsrc); walk(e.hi, env, fsrc)
            walk(e.body, {**env, e.var: (NAT, None)}, fsrc)
        elif isinstance(e, ListExpr):
            for x in e.elems:
                walk(x, env, fsrc)
        elif isinstance(e, WithExpr):
            walk(e.base, env, fsrc)
            for k, v in e.puts:
                walk(k, env, fsrc); walk(v, env, fsrc)
        elif isinstance(e, Block):
            sub = dict(env)
            for st in e.stmts:
                if isinstance(st, LetStmt):
                    walk(st.expr, sub, fsrc)
                    sub[st.name] = (value_type(st.ty, tm.consts) if st.ty else types.type_of(st.expr, sub), None)
                elif isinstance(st, ExprStmt):
                    walk(st.expr, sub, fsrc)
            walk(e.tail_expr, sub, fsrc)

    def walk_invs(blk, env, fsrc):
        if blk is None:
            return
        sub = dict(env)
        for st in blk.stmts:
            if isinstance(st, (LetStmt, VarStmt)):
                e = st.expr if isinstance(st, LetStmt) else st.init
                sub[st.name] = (value_type(st.ty, tm.consts) if st.ty else (types.type_of(e, sub) if e else None), None)
            elif isinstance(st, ForStmt):
                lsub = {**sub, st.var: (NAT, None)}
                for inv in st.invariants:
                    walk(inv, lsub, fsrc)
                walk_invs(st.body, {**sub, st.var: (64, None)}, fsrc)
            elif isinstance(st, WhileStmt):
                for inv in st.invariants:
                    walk(inv, sub, fsrc)
                walk_invs(st.body, sub, fsrc)
            elif isinstance(st, IfStmt):
                walk_invs(st.then_blk, sub, fsrc)
                walk_invs(Block([st.else_blk], None) if isinstance(st.else_blk, IfStmt) else st.else_blk, sub, fsrc)
            elif isinstance(st, (TargetBlockStmt, Block)):
                walk_invs(st.body if isinstance(st, TargetBlockStmt) else st, sub, fsrc)

    for sf in tm.spec_order:
        senv = {p.name: (value_type(p.ty, tm.consts), None) for p in sf.params}
        walk(sf.body, senv, getattr(sf, "_src", src))
    for fn in tm.fn_order:
        fsrc = getattr(fn, "_src", src)
        fenv = {p.name: (value_type(p.ty, tm.consts), None) for p in fn.params}
        cenv = dict(fenv)
        if fn.ret is not None:
            cenv["result"] = (value_type(fn.ret, tm.consts), None)
        for cl in fn.contracts:
            if cl.kind in ("requires", "ensures", "reveal"):
                for e in cl.items:
                    walk(e, cenv if cl.kind == "ensures" else fenv, fsrc)
        walk_invs(fn.body, fenv, fsrc)


def _check_narrow_wraps(fn, tm, src):
    """`+%`, `-%` and `*%` of narrow values. At 32 bits a machine has instructions for them: they are marked here for
    the compiler to take those. At 8 and 16 bits it works on whole registers, and the bits above the width stay
    until something cuts them off. A store of that width does, and so do a mask and `uN(...)`; where nothing does,
    the source has to say it, for it is an instruction of its own."""
    from ode2_acc import format_expr
    types = _CodeTypes(tm)

    def value(e, env, keeps=None):
        """`keeps`: how many low bits of `e` its use looks at, or None for all of them."""
        if isinstance(e, BinExpr):
            low, rest = e.op in ("+%", "-%", "*%", "+", "-", "*", "&", "|", "^"), None
            if e.op in ("+%", "-%", "*%"):
                if types.type_of(e, env) == 32:
                    e.bits = rest = 32
                else:
                    cut_off(e, env, keeps)
            if e.op == "&":
                for mask in (e.lhs, e.rhs):
                    k = eval_const_int(mask, tm.consts) if isinstance(mask, (IntLit, IdentExpr)) else None
                    if k is not None and k >= 0:
                        rest = k.bit_length() if rest is None else min(rest, k.bit_length())
            if e.op == ">>>":
                w = types.type_of(e.lhs, env)
                if w not in (32, 64, LIT):
                    kind = f"`u{w}`" if isinstance(w, int) else f"`{w}`" if w else "not a `u32` or `u64`"
                    raise Ode2TypeErr(f"{src}: line {e.line}: `{format_expr(e)}` turns 32 or 64 bits, and `{format_expr(e.lhs)}` is {kind}; "
                                      f"write `u32({format_expr(e.lhs)}) >>> {format_expr(e.rhs)}` or `u64({format_expr(e.lhs)}) >>> {format_expr(e.rhs)}`")
                e.bits = keeps = 64 if w == 64 else 32
            rest = keeps if rest is None else rest if keeps is None else min(rest, keeps)
            value(e.lhs, env, rest if low or e.op in ("<<", ">>>") else None)
            value(e.rhs, env, rest if low else None)
        elif isinstance(e, UnaryExpr):
            value(e.expr, env, None if e.op == "!" else keeps)
        elif isinstance(e, CallExpr):
            nm = e.callee.name if isinstance(e.callee, IdentExpr) else None
            for i, a in enumerate(e.args):
                if nm in INT_BITS:
                    value(a, env, INT_BITS[nm] if keeps is None else min(INT_BITS[nm], keeps))
                elif nm == "select":
                    value(a, env, keeps if i else None)
                else:                                 # (a lane takes 32 bits of a general register)
                    value(a, env, None if nm is None or nm in tm.fns else 32)
        elif isinstance(e, IndexExpr):
            value(e.idx, env)

    def cut_off(e, env, keeps):
        w = types.type_of(e, env)
        if isinstance(w, int) and w < 64 and (keeps is None or keeps > w):
            text = format_expr(e)
            raise Ode2TypeErr(f"{src}: line {e.line}: `{text}` on `u{w}` values leaves more than {w} bits in the register, and nothing here cuts them off; "
                              f"write `u{w}({text})`")

    def block(blk, env):
        env = dict(env)
        for st in blk.stmts if blk is not None else ():
            if isinstance(st, (LetStmt, VarStmt)):
                e = st.expr if isinstance(st, LetStmt) else st.init
                if e is not None:
                    value(e, env)
                ty = st.ty or _infer_expr_type(e, {nm: t[1] for nm, t in env.items()}, tm)
                env[st.name] = (value_type(ty, tm.consts) if ty is not None else types.type_of(e, env), ty)
            elif isinstance(st, AssignStmt):
                w = None if isinstance(st.target, IdentExpr) else types.type_of(st.target, env)
                value(st.expr, env, w if isinstance(w, int) else None)
                if isinstance(st.target, IndexExpr):
                    value(st.target.idx, env)
            elif isinstance(st, (ExprStmt, ReturnStmt)):
                value(st.expr, env)
            elif isinstance(st, IfStmt):
                value(st.cond, env)
                block(st.then_blk, env)
                block(Block([st.else_blk], None) if isinstance(st.else_blk, IfStmt) else st.else_blk, env)
            elif isinstance(st, ForStmt):
                value(st.lo, env)
                value(st.hi, env)
                block(st.body, {**env, st.var: (64, None)})
            elif isinstance(st, WhileStmt):
                value(st.cond, env)
                block(st.body, env)
            elif isinstance(st, TargetBlockStmt):
                block(st.body, env)
            elif isinstance(st, Block):
                block(st, env)

    block(fn.body, {p.name: (value_type(p.ty, tm.consts), p.ty) for p in fn.params})


def _check_starts(fn, src):
    """Where an array begins, `a.start`: the code compares it with where another one begins, to choose a direction. It is no number that a contract or an invariant speaks of."""
    arrays = {p.name for p in fn.params if isinstance(p.ty.base, RefType) and isinstance(p.ty.base.inner.base, (ArrayType, SliceType))}
    begins = lambda e: isinstance(e, FieldExpr) and e.field == "start" and isinstance(e.base, IdentExpr) and e.base.name in arrays
    said = [fn.contracts, *(s.invariants for s in syntax_nodes(fn.body) if hasattr(s, "invariants"))]
    compared = {id(x) for e in syntax_nodes(fn.body) if isinstance(e, BinExpr) and e.op in ("<", "<=", ">", ">=") and begins(e.lhs) and begins(e.rhs) for x in (e.lhs, e.rhs)}
    for e in syntax_nodes(fn):
        if begins(e) and id(e) not in compared - {id(x) for x in syntax_nodes(said)}:
            raise Ode2TypeErr(f"{src}: line {e.line}: `{e.base.name}.start` is where the array begins: code can compare it with where another one begins, and no more")


def _check_fn_body(fn, tm, env_types, bounds, clean_vars, readonly_caps, out_caps, mut_caps, has_reveal, src, old_caps=None):
    old_ok = mut_caps if old_caps is None else old_caps
    # Keep declaration identity through lowering. Later declarations can
    # reuse a spelling in a disjoint block with a different layout.
    local_types = {}

    def _check_expr_caps(expr, ro, outs, cl, mw, has_rev, line, cur_env=None):
        if expr is None:
            return
        if isinstance(expr, CallExpr):
            if isinstance(expr.callee, FieldExpr) and expr.callee.field in VIEWS and len(expr.args) == 1:
                _check_call_aliasing(expr, src)
                root = expr.callee.base
                while isinstance(root, (FieldExpr, IndexExpr)):
                    root = root.base
                if isinstance(root, IdentExpr) and root.name in outs:
                    raise Ode2TypeErr(f"{src}: line {expr.line}: cannot read write-only `out` parameter `{root.name}` (keep values you need to reread in local working storage, then write to `{root.name}`)")
                if not has_rev and not _expr_is_trace_clean(expr.args[0], cl, tm.structs, tm.fn_trace_ret, mw, tm.consts, cur_env):
                    raise Ode2TypeErr(f"{src}: line {expr.line}: offset expression in `.{expr.callee.field}(...)` may depend on oblivious values kept out of the trace")
                _check_expr_caps(expr.args[0], ro, outs, cl, mw, has_rev, line, cur_env)
                return
            if isinstance(expr.callee, IdentExpr) and expr.callee.name == "select" and len(expr.args) == 3:
                _check_call_aliasing(expr, src)
                bad_call = _first_real_call(expr.args[1]) or _first_real_call(expr.args[2])
                if bad_call is not None:
                    raise Ode2TypeErr(
                        f"{src}: line {expr.line}: `select(cond, t, f)` is eager and cannot contain function call `{bad_call}(...)` in its arms; "
                        f"use `if`/`else` when the condition is `vartime`-authorized, or bind safe calls with `let t = {bad_call}(...)` before `select`"
                    )
            # Elaborate implicit read-only aggregate call arguments against callee formals before aliasing & mode checks.
            cal = tm.fns.get(expr.callee.name) if isinstance(expr.callee, IdentExpr) else None
            ro_agg_roots = []
            if cal is not None and len(expr.args) == len(cal.params):
                new_args = []
                for fp, a in zip(cal.params, expr.args):
                    if isinstance(a, RefExpr):
                        new_args.append(a)
                    elif isinstance(fp.ty.base, RefType) and fp.ty.base.mode == "ref":
                        if not _is_place_expr(a):
                            raise Ode2TypeErr(f"{src}: line {a.line}: argument for read-only aggregate parameter `{fp.name}` must be a place")
                        rt = _place_root_ident(a)
                        if rt is not None:
                            if rt in outs:
                                raise Ode2TypeErr(f"{src}: line {a.line}: cannot pass write-only `out` `{rt}` as read-only")
                            ro_agg_roots.append((a.line, rt, fp.name, isinstance(a, SliceExpr)))
                        aty = _infer_expr_type(a, cur_env or {}, tm)
                        is_bare_slice = (
                            isinstance(a, IdentExpr) and aty is not None
                            and isinstance(aty.base, RefType) and aty.base.mode == "ref"
                            and isinstance(aty.base.inner.base, SliceType)
                        )
                        new_args.append(a if is_bare_slice else RefExpr(mode="ref", expr=a, line=a.line))
                    elif isinstance(fp.ty.base, RefType) and fp.ty.base.mode in ("out", "mut"):
                        rt = _place_root_ident(a)
                        if rt is not None and rt in ro:
                            raise Ode2TypeErr(f"{src}: line {a.line}: cannot pass read-only `{rt}` as `{fp.ty.base.mode}`")
                        new_args.append(a)
                    else:
                        new_args.append(a)
                expr.args = new_args
            _check_call_aliasing(expr, src, cal)
            # Also enforce read-only slice vs `out`/`mut` aliasing (`f(s, mut s)`), unless callee allows sharing that pair
            # or both arguments are sub-slices whose disjointness is checked by the verifier.
            shared_pairs = _fn_shared_pairs(cal)
            write_roots = {}
            for idx_a, a in enumerate(expr.args):
                fp_nm = cal.params[idx_a].name if cal is not None and idx_a < len(cal.params) else None
                if isinstance(a, RefExpr) and a.mode in ("out", "mut"):
                    rt = _place_root_ident(a.expr)
                    if rt is not None:
                        write_roots.setdefault(rt, set()).add((fp_nm, isinstance(a.expr, SliceExpr)))
                elif cal is not None and idx_a < len(cal.params):
                    fp = cal.params[idx_a]
                    if isinstance(fp.ty.base, RefType) and fp.ty.base.mode in ("out", "mut"):
                        rt = _place_root_ident(a)
                        if rt is not None:
                            write_roots.setdefault(rt, set()).add((fp_nm, isinstance(a, SliceExpr)))
            for ln_a, rt, r_fp, r_sl in ro_agg_roots:
                if rt in write_roots and any((w_fp, r_fp) not in shared_pairs and not (w_sl and r_sl) for w_fp, w_sl in write_roots[rt]):
                    raise Ode2TypeErr(f"{src}: line {ln_a}: capability aliasing violation on `{rt}` (passed as both read-only and `out`/`mut` in the same call)")
            # Directional `vartime` call checks when callee signature is known.
            if cal is not None and not has_rev and len(expr.args) == len(cal.params):
                callee_has_ko_in = any(
                    not (isinstance(fp.ty.base, RefType) and fp.ty.base.mode == "out")
                    and not _is_trace_type(fp.ty, tm.structs)
                    for fp in cal.params
                )
                call_has_ko_in = any(
                    not (isinstance(a, RefExpr) and a.mode == "out")
                    and not _expr_is_trace_clean(a, cl, tm.structs, tm.fn_trace_ret, mw, tm.consts, cur_env)
                    for a in expr.args
                )
                for fp, a in zip(cal.params, expr.args):
                    f_vt = _is_trace_type(fp.ty, tm.structs)
                    f_mode = fp.ty.base.mode if isinstance(fp.ty.base, RefType) else "val"
                    if f_mode in ("val", "ref"):
                        a_vt = _expr_is_trace_clean(a, cl, tm.structs, tm.fn_trace_ret, mw, tm.consts, cur_env)
                        if f_vt and not a_vt:
                            raise Ode2TypeErr(f"{src}: line {a.line}: cannot pass value kept out of the trace to `vartime` parameter `{fp.name}` of `{cal.name}`")
                    elif f_mode == "out":
                        at = _infer_expr_type(a.expr if isinstance(a, RefExpr) else a, cur_env or {}, tm)
                        a_vt = _is_trace_type(at, tm.structs) if at is not None else False
                        if a_vt and not f_vt and (callee_has_ko_in or call_has_ko_in):
                            raise Ode2TypeErr(f"{src}: line {a.line}: cannot pass `vartime` destination to `out` parameter `{fp.name}` of `{cal.name}` that may receive values kept out of the trace")
                    elif f_mode == "mut":
                        rt_a = _place_root_ident(a.expr if isinstance(a, RefExpr) else a)
                        at = _infer_expr_type(a.expr if isinstance(a, RefExpr) else a, cur_env or {}, tm)
                        a_ty_vt = _is_trace_type(at, tm.structs) if at is not None else False
                        a_live_vt = (rt_a in cl) if rt_a is not None else _expr_is_trace_clean(a, cl, tm.structs, tm.fn_trace_ret, mw, tm.consts, cur_env)
                        if f_vt and not (a_ty_vt or a_live_vt):
                            raise Ode2TypeErr(f"{src}: line {a.line}: cannot pass value kept out of the trace to `mut` `vartime` parameter `{fp.name}` of `{cal.name}`")
                        if not f_vt and a_ty_vt and (callee_has_ko_in or call_has_ko_in):
                            raise Ode2TypeErr(f"{src}: line {a.line}: cannot pass `vartime` place to `mut` parameter `{fp.name}` of `{cal.name}` that may receive values kept out of the trace")
            for idx_a, a in enumerate(expr.args):
                fp_mode = (cal.params[idx_a].ty.base.mode if cal is not None and idx_a < len(cal.params)
                           and isinstance(cal.params[idx_a].ty.base, RefType) else None)
                if isinstance(a, SliceExpr) and fp_mode == "out":
                    if not has_rev and (not _expr_is_trace_clean(a.lo, cl, tm.structs, tm.fn_trace_ret, mw, tm.consts, cur_env)
                                        or not _expr_is_trace_clean(a.hi, cl, tm.structs, tm.fn_trace_ret, mw, tm.consts, cur_env)):
                        raise Ode2TypeErr(f"{src}: line {a.line}: slice bounds may depend on oblivious values kept out of the trace")
                    _check_expr_caps(a.lo, ro, outs, cl, mw, has_rev, line, cur_env)
                    _check_expr_caps(a.hi, ro, outs, cl, mw, has_rev, line, cur_env)
                elif isinstance(a, RefExpr):
                    root = a.expr
                    while isinstance(root, (FieldExpr, IndexExpr, SliceExpr)):
                        root = root.base
                    if isinstance(root, IdentExpr):
                        if a.mode in ("out", "mut") and root.name in ro:
                            raise Ode2TypeErr(f"{src}: line {a.line}: cannot pass read-only `{root.name}` as `{a.mode}`")
                        if a.mode == "ref" and root.name in outs:
                            raise Ode2TypeErr(f"{src}: line {a.line}: cannot pass write-only `out` `{root.name}` as read-only")
                    if isinstance(a.expr, IndexExpr):
                        if not has_rev and not _expr_is_trace_clean(a.expr.idx, cl, tm.structs, tm.fn_trace_ret, mw, tm.consts, cur_env):
                            raise Ode2TypeErr(f"{src}: line {a.line}: index expression may depend on oblivious values kept out of the trace")
                else:
                    _check_expr_caps(a, ro, outs, cl, mw, has_rev, line, cur_env)
        elif isinstance(expr, RefExpr):
            root = expr.expr
            while isinstance(root, (FieldExpr, IndexExpr, SliceExpr)):
                root = root.base
            if isinstance(root, IdentExpr):
                if expr.mode in ("out", "mut") and root.name in ro:
                    raise Ode2TypeErr(f"{src}: line {expr.line}: cannot pass read-only `{root.name}` as `{expr.mode}`")
                if expr.mode == "ref" and root.name in outs:
                    raise Ode2TypeErr(f"{src}: line {expr.line}: cannot pass write-only `out` `{root.name}` as a read-only argument")
            if isinstance(expr.expr, IndexExpr) and not has_rev and not _expr_is_trace_clean(expr.expr.idx, cl, tm.structs, tm.fn_trace_ret, mw, tm.consts, cur_env):
                raise Ode2TypeErr(f"{src}: line {expr.line}: index expression may depend on oblivious values kept out of the trace")
        elif isinstance(expr, IndexExpr):
            root = expr.base
            while isinstance(root, (FieldExpr, IndexExpr)):
                root = root.base
            if isinstance(root, IdentExpr) and root.name in outs:
                raise Ode2TypeErr(f"{src}: line {expr.line}: cannot read write-only `out` parameter `{root.name}` (keep values you need to reread in local working storage, then write to `{root.name}`)")
            if not has_rev and not _expr_is_trace_clean(expr.idx, cl, tm.structs, tm.fn_trace_ret, mw, tm.consts, cur_env):
                raise Ode2TypeErr(f"{src}: line {expr.line}: index expression may depend on oblivious values kept out of the trace")
            _check_expr_caps(expr.base, ro, outs, cl, mw, has_rev, line, cur_env)
            _check_expr_caps(expr.idx, ro, outs, cl, mw, has_rev, line, cur_env)
        elif isinstance(expr, SliceExpr):
            root = expr.base
            while isinstance(root, (FieldExpr, IndexExpr, SliceExpr)):
                root = root.base
            if isinstance(root, IdentExpr) and root.name in outs:
                raise Ode2TypeErr(f"{src}: line {expr.line}: cannot read write-only `out` parameter `{root.name}`")
            _check_expr_caps(expr.base, ro, outs, cl, mw, has_rev, line)
            _check_expr_caps(expr.lo, ro, outs, cl, mw, has_rev, line)
            _check_expr_caps(expr.hi, ro, outs, cl, mw, has_rev, line)
        elif isinstance(expr, FieldExpr):
            if isinstance(expr.base, IdentExpr) and expr.base.name in outs and expr.field not in ("len", "start"):
                raise Ode2TypeErr(f"{src}: line {expr.line}: cannot read write-only `out` parameter `{expr.base.name}`")
            _check_expr_caps(expr.base, ro, outs, cl, mw, has_rev, line)
        elif isinstance(expr, BinExpr):
            _check_expr_caps(expr.lhs, ro, outs, cl, mw, has_rev, line)
            _check_expr_caps(expr.rhs, ro, outs, cl, mw, has_rev, line)
        elif isinstance(expr, UnaryExpr):
            _check_expr_caps(expr.expr, ro, outs, cl, mw, has_rev, line)
        elif isinstance(expr, ListExpr):
            for e in expr.elems:
                _check_expr_caps(e, ro, outs, cl, mw, has_rev, line)
        elif isinstance(expr, CompExpr):
            _check_expr_caps(expr.body, ro, outs, cl, mw, has_rev, line)
            _check_expr_caps(expr.lo, ro, outs, cl, mw, has_rev, line)
            _check_expr_caps(expr.hi, ro, outs, cl, mw, has_rev, line)
        elif isinstance(expr, WithExpr):
            _check_expr_caps(expr.base, ro, outs, cl, mw, has_rev, line)
            for k, v in expr.puts:
                _check_expr_caps(k, ro, outs, cl, mw, has_rev, line)
                _check_expr_caps(v, ro, outs, cl, mw, has_rev, line)

    def _trace_blame(expr, cl):
        bad = _oblivious_names(expr, cl, tm.structs, tm.fn_trace_params)
        return f" (non-trace value(s): {', '.join(bad)})" if bad else ""

    def _update_out_arg_clean(expr, cur_cl, cur_mw, cur_env=None):
        """Propagate `vartime`-cleanliness into local buffers/records written via `out`/`mut` call arguments."""
        if not isinstance(expr, CallExpr):
            return
        read_clean = _expr_is_trace_clean(expr, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env)
        for a in expr.args:
            if isinstance(a, RefExpr) and a.mode in ("out", "mut"):
                root = a.expr
                while isinstance(root, (FieldExpr, IndexExpr, SliceExpr)):
                    root = root.base
                if isinstance(root, IdentExpr) and root.name not in out_caps and root.name not in readonly_caps:
                    if root.name in cur_mw:
                        cur_mw[root.name] = []
                    if read_clean and a.mode == "out":
                        cur_cl.add(root.name)
                    elif not read_clean:
                        cur_cl.discard(root.name)

    spec_types = _types_of(tm.spec_fns, tm.consts)

    def check_invariants(invs, env):
        for inv in split_conj_clauses(invs):
            _check_old_usage(inv, old_ok, None, src)
            _check_promised_size(inv, env, tm.spec_fns, tm.structs, tm.consts, src)
            _check_given_arrays(inv, {nm: (value_type(ty, tm.consts), None) for nm, ty in env.items()}, spec_types, src)
            # In a whole-array or slice invariant (`b == ...` or `b[lo..hi] == ...`), what `b` held at entry is `old(b)`.
            at = inv.lhs if isinstance(inv, BinExpr) and inv.op == "==" else None
            arrays = {nm: True for nm in mut_caps if _base_struct_name(env_types[nm]) is None and env.get(nm) is env_types[nm]}
            if isinstance(at, IdentExpr) and (at.name in mut_caps or at.name in out_caps or (at.name in env and isinstance(env[at.name].base, ArrayType))):
                _check_mut_requires_old([inv.rhs], arrays, "in an `invariant`", src)
            elif isinstance(at, SliceExpr) and isinstance(at.base, IdentExpr):
                _check_mut_requires_old([at.lo, at.hi, inv.rhs], arrays, "in an `invariant`", src)

    def walk_block(blk, l_env, l_bounds, l_clean, l_mw):
        cur_env = dict(l_env)
        cur_b = dict(l_bounds)
        cur_cl = set(l_clean)
        cur_mw = {k: list(v) for k, v in l_mw.items()}
        shadowed = {}
        for st in blk.stmts:
            if isinstance(st, (LetStmt, VarStmt)):
                # The initializer reads the enclosing bindings, including their
                # bounds. A declaration cannot justify its own narrowing.
                mutable = isinstance(st, VarStmt)
                expr = st.init if mutable else st.expr
                if st.ty is not None:
                    rty = resolve_type_alias(st.ty, tm.type_aliases, tm.consts, src)
                    st.ty = rty
                    if expr is not None:
                        kind = 'var' if mutable else 'let'
                        _check_no_silent_narrow(rty, expr, cur_env, cur_b, tm.consts, src, st.line, f"`{kind} {st.name}`")
                else:
                    rty = _infer_expr_type(expr, cur_env, tm) or TypeRef(base=IntType('u64', line=st.line), line=st.line)
                _check_expr_caps(expr, readonly_caps, out_caps, cur_cl, cur_mw, has_reveal, st.line, cur_env)
                expr_clean = (expr is None or _expr_is_trace_clean(expr, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env))
                if not has_reveal and expr is not None and st.ty is not None and _is_trace_type(rty, tm.structs) and not expr_clean:
                    raise Ode2TypeErr(f"{src}: line {st.line}: cannot relabel value kept out of the trace as `vartime` in `{'var' if mutable else 'let'} {st.name}`")
                clean = True if expr is None else expr_clean
                if expr is not None:
                    _update_out_arg_clean(expr, cur_cl, cur_mw)
                if st.name in l_env:
                    shadowed.setdefault(st.name, st.name in cur_cl)
                cur_env[st.name] = local_types[id(st)] = rty
                cur_b.pop(st.name, None)
                sb = _scalar_bounds(rty, tm.consts, src)
                if sb:
                    cur_b[st.name] = sb
                if clean:
                    cur_cl.add(st.name)
                else:
                    cur_cl.discard(st.name)
                if mutable and isinstance(rty.base, ArrayType) and isinstance(rty.base.elem.base, NamedType) and rty.base.elem.base.name in tm.structs:
                    raise Ode2TypeErr(
                        f"{src}: line {st.line}: local array of records `var {st.name}: [...]{rty.base.elem.base.name}` "
                        f"is not supported (implicit SoA lowering is removed; declare separate parallel arrays per field)"
                    )
            elif isinstance(st, AssignStmt):
                root = st.target
                is_wide_store = (
                    isinstance(root, CallExpr) and isinstance(root.callee, FieldExpr)
                    and root.callee.field in VIEWS and len(root.args) == 1
                )
                if is_wide_store:
                    if not has_reveal and not _expr_is_trace_clean(root.args[0], cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env):
                        raise Ode2TypeErr(
                            f"{src}: line {st.line}: offset expression in `.{root.callee.field}(...)` store may depend on oblivious values kept out of the trace"
                        )
                    _check_expr_caps(root.args[0], readonly_caps, out_caps, cur_cl, cur_mw, has_reveal, st.line, cur_env)
                    root = root.callee.base
                while isinstance(root, (FieldExpr, IndexExpr)):
                    root = root.base
                if isinstance(root, IdentExpr) and root.name in readonly_caps:
                    raise Ode2TypeErr(f"{src}: line {st.line}: cannot mutate read-only parameter `{root.name}`")
                if isinstance(st.target, IdentExpr) and st.target.name in cur_env:
                    _check_no_silent_narrow(cur_env[st.target.name], st.expr, cur_env, cur_b, tm.consts, src, st.line, f"assignment to `{st.target.name}`")
                    sb = _scalar_bounds(cur_env[st.target.name], tm.consts, src)
                    if sb:
                        cur_b[st.target.name] = sb
                    else:
                        cur_b.pop(st.target.name, None)
                if isinstance(st.target, IndexExpr):
                    if not has_reveal and not _expr_is_trace_clean(st.target.idx, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env):
                        raise Ode2TypeErr(
                            f"{src}: line {st.line}: index expression may depend on oblivious values kept out of the trace "
                            f"(mark parameter `vartime T` or declare `reveal`)"
                        )
                _check_expr_caps(st.expr, readonly_caps, out_caps, cur_cl, cur_mw, has_reveal, st.line, cur_env)
                rhs_clean = _expr_is_trace_clean(st.expr, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env)
                tgt_ty = _infer_expr_type(st.target, cur_env, tm)
                is_mut_byte_store = (
                    (isinstance(st.target, IndexExpr) and isinstance(st.target.base, IdentExpr) and st.target.base.name in cur_mw)
                    or (is_wide_store and isinstance(st.target.callee.base, IdentExpr) and st.target.callee.base.name in cur_mw)
                )
                if not has_reveal and not is_mut_byte_store and tgt_ty is not None and _is_trace_type(tgt_ty, tm.structs) and not rhs_clean:
                    raise Ode2TypeErr(f"{src}: line {st.line}: cannot store value kept out of the trace into `vartime` destination")
                _update_out_arg_clean(st.expr, cur_cl, cur_mw)
                if isinstance(st.target, IdentExpr):
                    if rhs_clean:
                        cur_cl.add(st.target.name)
                    else:
                        cur_cl.discard(st.target.name)
                elif is_wide_store and isinstance(st.target.callee.base, IdentExpr) and st.target.callee.base.name in cur_mw:
                    bnm = st.target.callee.base.name
                    if st.target.callee.field in INT_BYTES:
                        width = INT_BYTES[st.target.callee.field]
                        ok = _idx_key(st.target.args[0], tm.consts)
                        if ok[0] == "c":
                            for b in range(width):
                                cur_mw[bnm].insert(0, (("c", ok[1] + b), rhs_clean))
                        else:
                            cur_mw[bnm].insert(0, (ok, rhs_clean))
                    elif not rhs_clean:
                        cur_cl.discard(bnm)
                        cur_mw[bnm] = []
                elif isinstance(st.target, IndexExpr) and isinstance(st.target.base, IdentExpr) and st.target.base.name in cur_mw:
                    cur_mw[st.target.base.name].insert(0, (_idx_key(st.target.idx, tm.consts), rhs_clean))
                elif isinstance(st.target, (FieldExpr, IndexExpr)):
                    root = st.target.base
                    while isinstance(root, (FieldExpr, IndexExpr)):
                        root = root.base
                    if isinstance(root, IdentExpr) and not rhs_clean:
                        cur_cl.discard(root.name)
            elif isinstance(st, ExprStmt):
                _check_expr_caps(st.expr, readonly_caps, out_caps, cur_cl, cur_mw, has_reveal, st.line, cur_env)
                _update_out_arg_clean(st.expr, cur_cl, cur_mw)
            elif isinstance(st, IfStmt):
                if not has_reveal and not _expr_is_trace_clean(st.cond, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env):
                    raise Ode2TypeErr(
                        f"{src}: line {st.line}: branch condition may depend on values kept out of the trace"
                        f"{_trace_blame(st.cond, cur_cl)} "
                        f"(derive the condition from `vartime`-authorized inputs/helper returns, or use eager branchless `select(...)` for pure scalar choices without conditional memory accesses)"
                    )
                _check_expr_caps(st.cond, readonly_caps, out_caps, cur_cl, cur_mw, has_reveal, st.line, cur_env)
                tb, eb = _narrow_from_cond(st.cond, cur_b, tm.consts, src)
                then_mw = {k: list(v) for k, v in cur_mw.items()}
                else_mw = {k: list(v) for k, v in cur_mw.items()}
                then_cl = walk_block(st.then_blk, cur_env, tb, cur_cl, then_mw)
                if isinstance(st.else_blk, IfStmt):
                    else_cl = walk_block(Block(stmts=[st.else_blk], line=st.else_blk.line), cur_env, eb, cur_cl, else_mw)
                elif isinstance(st.else_blk, Block):
                    else_cl = walk_block(st.else_blk, cur_env, eb, cur_cl, else_mw)
                else:
                    else_cl = set(cur_cl)
                cur_cl = cur_cl & then_cl & else_cl
                for k in list(cur_mw):
                    if any(not c for _, c in then_mw[k]) or any(not c for _, c in else_mw[k]):
                        cur_cl.discard(k)
                        cur_mw[k] = []
                    elif then_mw[k] == else_mw[k]:
                        cur_mw[k] = then_mw[k]
                    else:
                        cur_mw[k] = []
            elif isinstance(st, JoinStmt):
                check_invariants(st.invariants, cur_env)
                for k in list(cur_mw):
                    if any(not c for _, c in cur_mw[k]):
                        cur_cl.discard(k)
                    cur_mw[k] = []
            elif isinstance(st, ForStmt):
                if not has_reveal and (not _expr_is_trace_clean(st.lo, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env) or not _expr_is_trace_clean(st.hi, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env)):
                    bad_e = st.lo if not _expr_is_trace_clean(st.lo, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env) else st.hi
                    raise Ode2TypeErr(
                        f"{src}: line {st.line}: `for` loop bounds must be `vartime`-authorized{_trace_blame(bad_e, cur_cl)}"
                    )
                f_env = dict(cur_env)
                f_env[st.var] = TypeRef(base=IntType(name="u64", line=st.line), trace=True, line=st.line)
                local_types[id(st)] = f_env[st.var]
                check_invariants(st.invariants, f_env)
                for k in list(cur_mw):
                    if any(not c for _, c in cur_mw[k]):
                        cur_cl.discard(k)
                loop_mw = {k: [] for k in cur_mw}
                out_cl = walk_block(st.body, f_env, cur_b, set(cur_cl) | {st.var}, loop_mw)
                dirty_m = {k for k, ws in loop_mw.items() if any(not c for _, c in ws)}
                out_cl = out_cl - dirty_m
                if (cur_cl - out_cl):
                    cur_cl = cur_cl & out_cl
                    loop_mw = {k: [] for k in cur_mw}
                    out_cl = walk_block(st.body, f_env, cur_b, set(cur_cl) | {st.var}, loop_mw)
                    dirty_m = {k for k, ws in loop_mw.items() if any(not c for _, c in ws)}
                    cur_cl = (cur_cl & out_cl) - dirty_m
                cur_mw = {k: [] for k in cur_mw}
            elif isinstance(st, WhileStmt):
                if st.decreases is None:
                    raise Ode2TypeErr(f"{src}: line {st.line}: `while` loop must declare a `decreases` measure (Layer 1 totality)")
                if not has_reveal and not _expr_is_trace_clean(st.cond, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env):
                    raise Ode2TypeErr(
                        f"{src}: line {st.line}: `while` loop condition may depend on values kept out of the trace"
                        f"{_trace_blame(st.cond, cur_cl)} "
                        f"(drive the loop from `vartime`-authorized inputs/bounds or use a fixed-bound `for` loop with eager `select(...)` inside)"
                    )
                check_invariants(st.invariants, cur_env)
                for k in list(cur_mw):
                    if any(not c for _, c in cur_mw[k]):
                        cur_cl.discard(k)
                loop_mw = {k: [] for k in cur_mw}
                out_cl = walk_block(st.body, cur_env, cur_b, cur_cl, loop_mw)
                dirty_m = {k for k, ws in loop_mw.items() if any(not c for _, c in ws)}
                out_cl = out_cl - dirty_m
                if (cur_cl - out_cl):
                    cur_cl = cur_cl & out_cl
                    loop_mw = {k: [] for k in cur_mw}
                    if not has_reveal and not _expr_is_trace_clean(st.cond, cur_cl, tm.structs, tm.fn_trace_ret, loop_mw, tm.consts, cur_env):
                        raise Ode2TypeErr(
                            f"{src}: line {st.line}: `while` loop condition may depend on values kept out of the trace"
                            f"{_trace_blame(st.cond, cur_cl)} "
                            f"(drive the loop from `vartime`-authorized inputs/bounds or use a fixed-bound `for` loop with eager `select(...)` inside)"
                        )
                    out_cl = walk_block(st.body, cur_env, cur_b, cur_cl, loop_mw)
                    dirty_m = {k for k, ws in loop_mw.items() if any(not c for _, c in ws)}
                    cur_cl = (cur_cl & out_cl) - dirty_m
                cur_mw = {k: [] for k in cur_mw}
            elif isinstance(st, ReturnStmt):
                if st.expr is not None:
                    _check_expr_caps(st.expr, readonly_caps, out_caps, cur_cl, cur_mw, has_reveal, st.line, cur_env)
                    if (
                        not has_reveal
                        and fn.ret is not None
                        and _is_trace_type(fn.ret, tm.structs)
                        and not _expr_is_trace_clean(st.expr, cur_cl, tm.structs, tm.fn_trace_ret, cur_mw, tm.consts, cur_env)
                    ):
                        raise Ode2TypeErr(f"{src}: line {st.line}: cannot return value kept out of the trace from `vartime` return of `{fn.name}`")
            elif isinstance(st, TargetBlockStmt):
                out_cl = walk_block(st.body, cur_env, cur_b, cur_cl, cur_mw)
                cur_cl = cur_cl & out_cl
            elif isinstance(st, Block):
                out_cl = walk_block(st, cur_env, cur_b, cur_cl, cur_mw)
                cur_cl = cur_cl & out_cl
        for name, was_clean in shadowed.items():
            if was_clean:
                cur_cl.add(name)
            else:
                cur_cl.discard(name)
        return cur_cl

    walk_block(fn.body, env_types, bounds, clean_vars, {m: [] for m in mut_caps})
    return local_types


def check_module(file_ast):
    """Typecheck a staged `FileAst` (Layers 0-1) and build a `TypedModule`."""
    src = file_ast.src
    consts = {}
    type_aliases = {}
    structs = {}
    spec_fns = {}
    fns = {}
    fn_order = []
    fn_sig_errors = []
    spec_order = []
    use_aliases = {u.alias for u in file_ast.uses}

    for it in file_ast.items:
        if isinstance(it, ConstDecl):
            v = eval_const_int(it.expr, consts, src)
            if v is None:
                if isinstance(it.expr, (CompExpr, ListExpr)):
                    raise Ode2TypeErr(f"{src}: line {it.line}: `const {it.name}` binds an integer, not a table. "
                                      "Describe the mapping in a `spec fn`. A table read at run time needs explicit storage.")
                raise Ode2TypeErr(f"{src}: line {it.line}: `const {it.name}` value is not a compile-time integer constant")
            consts[it.name] = v
        elif isinstance(it, TypeDecl):
            if it.name in type_aliases:
                raise Ode2TypeErr(f"{src}: line {it.line}: duplicate `type {it.name}`")
            type_aliases[it.name] = it

    for it in file_ast.items:
        if isinstance(it, StructDecl):
            if it.name in structs:
                raise Ode2TypeErr(f"{src}: line {it.line}: duplicate `record {it.name}`")
            fls = []
            fmap = {}
            off = 0
            max_al = 1
            all_sc = True
            for fd in it.fields:
                rty = resolve_type_alias(fd.ty, type_aliases, consts, src)
                fd.ty = rty
                if _has_mutable_cap(rty) or isinstance(rty.base, RefType):
                    raise Ode2TypeErr(f"{src}: line {fd.line}: record `{it.name}` field `{fd.name}` cannot be `out` or `mut`")
                sz, al, eb = type_byte_size(rty, structs, consts, src)
                if off % al != 0:
                    off = (off + al - 1) // al * al
                fl = FieldLayout(name=fd.name, ty=rty, offset=off, size=sz, elem_bytes=eb)
                fls.append(fl)
                fmap[fd.name] = fl
                off += sz
                max_al = max(max_al, al)
                b = rty.base.base if isinstance(rty.base, PredType) else rty.base
                if not (isinstance(b, IntType) or (isinstance(b, PrimType) and b.name == "bool")):
                    all_sc = False
            tot = ((off + max_al - 1) // max_al * max_al) if off > 0 else 0
            all_tr = bool(fls) and all(_is_trace_type(fl.ty, structs) for fl in fls)
            structs[it.name] = StructLayout(
                name=it.name, decl=it, idx_params=it.idx_params, fields=fls,
                field_map=fmap, total_bytes=tot, align=max_al, all_scalar=all_sc, all_trace=all_tr,
            )

    for it in file_ast.items:
        nm = getattr(it, "name", None)
        if isinstance(nm, str) and nm.startswith("__ode2_"):
            raise Ode2TypeErr(f"{src}: line {it.line}: identifier `{nm}` uses compiler-reserved prefix `__ode2_`")
        if isinstance(it, SpecFnDecl):
            if it.name in spec_fns:
                raise Ode2TypeErr(f"{src}: line {it.line}: duplicate `spec fn {it.name}`")
            for p in it.params:
                p.ty = resolve_type_alias(p.ty, type_aliases, consts, src)
                if _has_mutable_cap(p.ty):
                    raise Ode2TypeErr(f"{src}: line {p.line}: `spec fn {it.name}` parameter `{p.name}` cannot be `out` or `mut` (Layer 0 is pure)")
            it.ret_ty = resolve_type_alias(it.ret_ty, type_aliases, consts, src)
            if it.decreases is None and any(isinstance(c, IdentExpr) and c.name == it.name for c in call_targets(it.body)):
                raise Ode2TypeErr(f"{src}: line {it.line}: recursive `spec fn {it.name}` must declare a `decreases` measure (Layer 0 totality)")
            spec_fns[it.name] = it
            spec_order.append(it)
        elif isinstance(it, FnDecl):
            if it.name in fns:
                raise Ode2TypeErr(f"{src}: line {it.line}: duplicate `fn {it.name}`")
            if not any(cl.kind == "ensures" for cl in it.contracts):
                fn_sig_errors.append((
                    it.name,
                    f"{src}: line {it.line}: callable `fn {it.name}` must declare an `ensures` contract "
                    f"(e.g. `ensures result == ...` or `ensures out == ...`, or declare `inline fn {it.name}` for an inlined template)",
                ))
                continue
            for p in it.params:
                p.ty = resolve_type_alias(p.ty, type_aliases, consts, src)
                if not isinstance(p.ty.base, RefType) and _is_aggregate_type(p.ty, structs):
                    p.ty = TypeRef(base=RefType(mode="ref", inner=p.ty, line=p.line), line=p.line)
                if isinstance(p.ty.base, RefType):
                    check_element_type(p.ty.base, f'{src}: line {p.line}: parameter `{p.name}`')
                    if isinstance(p.ty.base.inner.base, SliceType) and not isinstance(p.ty.base.inner.base.elem.base, IntType):
                        raise Ode2TypeErr(f"{src}: line {p.line}: parameter `{p.name}`: an array of any length is one of numbers: `[]u8`, `[]u16`, `[]u32` or `[]u64`")
            if it.ret is not None:
                it.ret = resolve_type_alias(it.ret, type_aliases, consts, src)
                if isinstance(it.ret.base, NamedType) and it.ret.base.name == 'void':
                    raise Ode2TypeErr(f'{src}: line {it.line}: `fn {it.name}`: instead of `-> void`, '
                                      'omit the arrow and type for a function with no scalar result.')
                contract_interval(it.ret, consts, f'{src}: line {it.line}: result of `{it.name}`')
            fns[it.name] = it
            fn_order.append(it)

    if fn_sig_errors:
        max_show = 12
        shown = fn_sig_errors[:max_show]
        combined = shown[0][1]
        for fnm, em in shown[1:]:
            combined += f"\n\nalso, in fn `{fnm}`:\n{em}"
        if len(fn_sig_errors) > max_show:
            combined += f"\n\n(... and {len(fn_sig_errors) - max_show} more error(s))"
        raise Ode2TypeErr(combined)

    tm = TypedModule(
        file_ast=file_ast, consts=consts, type_aliases=type_aliases, structs=structs,
        spec_fns=spec_fns, fns=fns, fn_order=fn_order, spec_order=spec_order,
        use_aliases=use_aliases, fn_trace_params={}, fn_local_types={},
    )
    _desugar_matches_in_module(tm, src)
    _check_spec_rotates(tm, src)

    # Pre-populate `fn_trace_params` for all functions before walking any body.
    for fn in fn_order:
        tlist = []
        for p in fn.params:
            if isinstance(p.ty.base, RefType) and isinstance(p.ty.base.inner.base, SliceType):
                tlist.append(f"{p.name}_len")
            if _is_trace_type(p.ty, structs):
                tlist.append(p.name)
        tm.fn_trace_params[fn.name] = tlist
        tm.fn_trace_ret[fn.name] = bool(fn.ret is not None and _is_trace_type(fn.ret, structs))

    fn_errors = []
    for fn in fn_order:
        try:
            env_types = {}
            bounds = {}
            clean_vars = set(consts.keys())
            ro_caps = set()
            out_caps = set()
            mut_caps = set()

            _check_starts(fn, src)
            for p in fn.params:
                clean_vars.discard(p.name)
                env_types[p.name] = p.ty
                sb = _scalar_bounds(p.ty, consts, src)
                if sb:
                    bounds[p.name] = sb
                b = p.ty.base
                if isinstance(b, RefType):
                    if b.mode == "ref":
                        ro_caps.add(p.name)
                    elif b.mode == "out":
                        out_caps.add(p.name)
                    elif b.mode == "mut":
                        mut_caps.add(p.name)
                    if isinstance(b.inner.base, SliceType):
                        clean_vars.add(f"{p.name}_len")
                    if _is_trace_type(p.ty, structs):
                        clean_vars.add(p.name)
                elif _is_trace_type(p.ty, structs):
                    clean_vars.add(p.name)

            has_reveal = any(cl.kind == "reveal" for cl in fn.contracts)
            old_caps = set(mut_caps) | ({b for _, b in _fn_shared_pairs(fn)} & ro_caps)
            settle_array_parts(fn.contracts, fn.params, consts, src)
            for cl in fn.contracts:
                if cl.kind == "requires":
                    for e in cl.items:
                        _check_old_usage(e, mut_caps, "`old(...)` has no place in a `requires`: a name stands for what is there at entry", src)
                        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name in SHARED | {"aligned"}:
                            continue
                        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name == "disjoint" and len(e.args) >= 3:
                            g = eval_const_int(e.args[-1], consts, src)
                            if g is None or g < 1 or (g & (g - 1)) != 0:
                                raise Ode2TypeErr(f"{src}: line {e.line}: `requires disjoint(..., G)` requires a power-of-two granule `G >= 1`")
                            continue
                        if bad := sorted(contents_in(e, _given_lengths(env_types)) & out_caps):
                            raise Ode2TypeErr(f"{src}: line {e.line}: `requires` cannot refer to `out` parameter `{bad[0]}` (it holds nothing at entry)")
                        _check_given_arrays(e, {nm: (value_type(ty, consts), None) for nm, ty in env_types.items()}, _types_of(spec_fns, consts), src)
                elif cl.kind == "ensures":
                    for e in cl.items:
                        part = promised_part(e)
                        what = e.lhs if isinstance(e, BinExpr) and e.op == "==" else None
                        whose = what.base if isinstance(what, FieldExpr) else what
                        of_array = part is not None or isinstance(whose, IdentExpr) and (whose.name in mut_caps or whose.name in out_caps)
                        _check_promised_size(e, env_types, spec_fns, structs, consts, src)
                        _check_given_arrays(e, {nm: (value_type(ty, consts), None) for nm, ty in env_types.items()}, _types_of(spec_fns, consts), src)
                        _check_old_usage(e, old_caps, None, src)
                        if of_array:
                            _check_mut_requires_old(e.rhs, {nm: _base_struct_name(env_types[nm]) is None for nm in mut_caps}, "on the right-hand side of `ensures`", src)

            if fn.body is None:
                if fn.extern_abi != 'C' or fn.calling is not None or fn.idx_params:
                    raise Ode2TypeErr(f'{src}: line {fn.line}: a pending header requires a fixed extern "C" interface')
                continue
            fn_src = getattr(fn, "_src", src)
            _check_narrow_wraps(fn, tm, fn_src)
            tm.fn_local_types[fn.name] = _check_fn_body(fn, tm, env_types, bounds, clean_vars, ro_caps, out_caps, mut_caps, has_reveal, fn_src, old_caps)
        except Ode2TypeErr as exc:
            fn_errors.append((fn.name, str(exc)))

    if fn_errors:
        max_show = 12
        shown = fn_errors[:max_show]
        combined = shown[0][1]
        for fnm, em in shown[1:]:
            combined += f"\n\nalso, in fn `{fnm}`:\n{em}"
        if len(fn_errors) > max_show:
            combined += f"\n\n(... and {len(fn_errors) - max_show} more error(s))"
        raise Ode2TypeErr(combined)

    return tm
