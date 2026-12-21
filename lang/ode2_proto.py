#!/usr/bin/env python3
"""Ode 2.0 compile-time staging pass (`proto` / `mixin` / `fix` + contracted `inline fn` lambdas).

Everything in this pass resolves 100% deterministically at compile time into flat `Ode-Total` AST
nodes (0 vtables, 0 indirect jumps, 0 `Core.lean` lines):
  1. `proto` / `mixin` / `fix` composition with open recursion (`self.m`), `super.m`, strict
     `override` checking, and **contravariant `needs(...)`** enforcement (an override cannot add
     ISA requirements beyond the `mixin`/`proto` capability declaration).
  2. Generic & contracted `inline fn` expansion including `comptime` arguments and higher-order
     `inline fn(...)` lambdas, forbidding `return` inside runtime loops inside `inline fn`.
  3. Compile-time constant integer evaluation (`const` declarations, `1 << 51`, etc.).
"""
import copy
from collections.abc import Set
from dataclasses import dataclass, replace
from ode2_parse import (
    FileAst, ConstDecl, TypeDecl, StructDecl, SpecFnDecl, InlineFnDecl, FnDecl, syntax_nodes,
    ProtoDecl, MixinDecl, ModuleDecl, ContractClause, Param, RetSpec,
    TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType, FnType,
    Block, LetStmt, VarStmt, AssignStmt, ExprStmt, IfStmt, MatchArm, MatchStmt, ForStmt, WhileStmt, UnrollStmt,
    JoinStmt, BreakStmt, ContinueStmt, ReturnStmt, DropStmt, TargetBlockStmt, AsmBlockStmt,
    IntLit, BoolLit, StrLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr,
    FieldExpr, IfExpr, MatchExpr, CompExpr, ListExpr, WithExpr, StructLitExpr, RefExpr, OldExpr, LambdaExpr,
)


class Ode2ProtoErr(Exception):
    """Compile-time staging error in `proto`/`mixin`/`fix` or `inline fn` expansion."""


def eval_const_int(expr, consts, src="<ode>"):
    """Evaluate a pure compile-time integer expression (`None` if non-constant)."""
    if isinstance(expr, IntLit):
        return expr.value
    if isinstance(expr, BoolLit):
        return 1 if expr.value else 0
    if isinstance(expr, IdentExpr):
        return consts.get(expr.name)
    if isinstance(expr, UnaryExpr):
        v = eval_const_int(expr.expr, consts, src)
        if v is None:
            return None
        if expr.op == "-":
            return -v
        if expr.op == "~":
            return ~v
        if expr.op == "!":
            return 0 if v else 1
        return None
    if isinstance(expr, BinExpr):
        a = eval_const_int(expr.lhs, consts, src)
        b = eval_const_int(expr.rhs, consts, src)
        if a is None or b is None:
            return None
        op = expr.op
        if op == "+": return a + b
        if op == "-": return a - b
        if op == "*": return a * b
        if op == "+%": return (a + b) & ((1 << 64) - 1)
        if op == "-%": return (a - b) & ((1 << 64) - 1)
        if op == "*%": return (a * b) & ((1 << 64) - 1)
        if op == "/": return a // b if b > 0 else None
        if op == "%": return a % b if b > 0 else None
        if op == "<<": return a << b if 0 <= b <= 128 else None
        if op == ">>": return a >> b if 0 <= b <= 128 else None
        if op == "&": return a & b
        if op == "|": return a | b
        if op == "^": return a ^ b
        if op == "==": return 1 if a == b else 0
        if op == "!=": return 1 if a != b else 0
        if op == "<": return 1 if a < b else 0
        if op == "<=": return 1 if a <= b else 0
        if op == ">": return 1 if a > b else 0
        if op == ">=": return 1 if a >= b else 0
    return None


def _item_name(item):
    return getattr(item, "name", None)


def _fn_needs(item):
    out = set()
    for cl in getattr(item, "contracts", ()):
        if cl.kind == "needs":
            out.update(cl.items)
    return out


def _member_needs(item):
    # Validate all written requirements against the prototype. Each
    # implementation still receives only the features of its own arm.
    out = _fn_needs(item)
    for arm in getattr(item.body, 'stmts', ()):
        if isinstance(arm, (TargetBlockStmt, AsmBlockStmt)):
            out.update(arm.needs)
    return out


@dataclass(frozen=True)
class _Scope:
    """Resolve qualified references without capturing local values."""
    src: str
    local: dict
    aliases: dict
    linked: frozenset
    values: Set = frozenset()
    callbacks: frozenset = frozenset()

    def bind(self, name):
        return replace(self, values=self.values | {name})

    def resolve(self, name, line, bound=()):
        if name in bound:
            return name
        if name in self.local:
            return self.local[name]
        if name in self.linked:
            raise Ode2ProtoErr(f"{self.src}: line {line}: name `{name}` belongs to another file; "
                             "use a local declaration or qualify the name through `use`")
        return name

    def expr(self, e):
        if isinstance(e, IdentExpr):
            name = self.resolve(e.name, e.line, self.values)
            return e if name == e.name else replace(e, name=name)
        if isinstance(e, FieldExpr):
            if isinstance(e.base, IdentExpr) and e.base.name not in self.values:
                exports = self.aliases.get(e.base.name, {})
                if e.field in exports:
                    return IdentExpr(name=exports[e.field], line=e.line)
            return replace(e, base=self.expr(e.base))
        if isinstance(e, CallExpr):
            # In f(f) only a function parameter can bind the first f.
            fn = e.callee
            if isinstance(fn, IdentExpr):
                fn = replace(fn, name=self.resolve(fn.name, fn.line, self.callbacks))
            else:
                fn = self.expr(fn)
            return replace(e, callee=fn, args=[self.expr(a) for a in e.args])
        if isinstance(e, BinExpr):
            return replace(e, lhs=self.expr(e.lhs), rhs=self.expr(e.rhs))
        if isinstance(e, (UnaryExpr, OldExpr, RefExpr)):
            return replace(e, expr=self.expr(e.expr))
        if isinstance(e, IndexExpr):
            return replace(e, base=self.expr(e.base), idx=self.expr(e.idx))
        if isinstance(e, SliceExpr):
            return replace(e, base=self.expr(e.base), lo=self.expr(e.lo), hi=self.expr(e.hi))
        if isinstance(e, IfExpr):
            return replace(e, cond=self.expr(e.cond), then_blk=self.block(e.then_blk), else_blk=self.expr(e.else_blk))
        if isinstance(e, MatchExpr):
            return replace(
                e,
                scrutinee=self.expr(e.scrutinee),
                arms=[replace(a, pats=[self.expr(p) for p in a.pats],
                              body=(self.block(a.body) if isinstance(a.body, Block) else self.expr(a.body)))
                      for a in e.arms],
            )
        if isinstance(e, Block):
            return self.block(e)
        if isinstance(e, CompExpr):
            return replace(e, body=self.bind(e.var).expr(e.body), lo=self.expr(e.lo), hi=self.expr(e.hi))
        if isinstance(e, ListExpr):
            return replace(e, elems=[self.expr(x) for x in e.elems])
        if isinstance(e, WithExpr):
            return replace(e, base=self.expr(e.base), puts=[(self.expr(k), self.expr(v)) for k, v in e.puts])
        if isinstance(e, StructLitExpr):
            return replace(e, name=self.resolve(e.name, e.line), fields=[(k, self.expr(v)) for k, v in e.fields])
        if isinstance(e, TypeRef):
            return replace(e, base=self.expr(e.base))
        if isinstance(e, IntType):
            return replace(e, lo=self.expr(e.lo), hi=self.expr(e.hi))
        if isinstance(e, ArrayType):
            return replace(e, elem=self.expr(e.elem), length=self.expr(e.length))
        if isinstance(e, SliceType):
            return replace(e, elem=self.expr(e.elem))
        if isinstance(e, RefType):
            return replace(e, inner=self.expr(e.inner), exit_type=self.expr(e.exit_type))
        if isinstance(e, NamedType):
            return replace(e, name=self.resolve(e.name, e.line), idx_args=[self.expr(a) for a in e.idx_args])
        if isinstance(e, PredType):
            return replace(e, base=self.expr(e.base), pred=self.bind(e.var).expr(e.pred))
        if isinstance(e, (LambdaExpr, FnType)):
            return self.function(e)
        return e

    def statement(self, s):
        if isinstance(s, LetStmt):
            return replace(s, ty=self.expr(s.ty), expr=self.expr(s.expr))
        if isinstance(s, VarStmt):
            return replace(s, ty=self.expr(s.ty), init=self.expr(s.init))
        if isinstance(s, AssignStmt):
            return replace(s, target=self.expr(s.target), expr=self.expr(s.expr))
        if isinstance(s, (ExprStmt, ReturnStmt)):
            return replace(s, expr=self.expr(s.expr))
        if isinstance(s, IfStmt):
            return replace(s, cond=self.expr(s.cond), then_blk=self.block(s.then_blk),
                           else_blk=self.statement(s.else_blk))
        if isinstance(s, MatchStmt):
            return replace(
                s,
                scrutinee=self.expr(s.scrutinee),
                arms=[replace(a, pats=[self.expr(p) for p in a.pats], body=self.block(a.body)) for a in s.arms],
            )
        if isinstance(s, ForStmt):
            inner = self.bind(s.var)
            return replace(s, lo=self.expr(s.lo), hi=self.expr(s.hi), body=inner.block(s.body),
                           invariants=[inner.expr(e) for e in s.invariants], decreases=inner.expr(s.decreases))
        if isinstance(s, WhileStmt):
            return replace(s, cond=self.expr(s.cond), body=self.block(s.body),
                           invariants=[self.expr(e) for e in s.invariants], decreases=self.expr(s.decreases))
        if isinstance(s, UnrollStmt):
            return replace(s, lo=self.expr(s.lo), hi=self.expr(s.hi), body=self.bind(s.var).block(s.body))
        if isinstance(s, JoinStmt):
            return replace(s, invariants=[self.expr(e) for e in s.invariants])
        if isinstance(s, TargetBlockStmt):
            return replace(s, body=self.block(s.body))
        if isinstance(s, Block):
            return self.block(s)
        return s

    def block(self, block):
        # Copy once per block. An initializer sees the preceding declarations;
        # the next statement sees its new binding, a sibling block does not.
        local = set(self.values)
        scope = replace(self, values=local)
        statements = []
        for s in block.stmts:
            statements.append(scope.statement(s))
            if isinstance(s, (LetStmt, VarStmt)):
                local.add(s.name)
        return replace(block, stmts=statements, tail_expr=scope.expr(block.tail_expr))

    def function(self, fn):
        scope = replace(self, values=self.values.union(p.name for p in fn.params),
                        callbacks=self.callbacks.union(p.name for p in fn.params if isinstance(p.ty.base, FnType)))
        for p in fn.params:
            p.ty = scope.expr(p.ty)
        if isinstance(fn, SpecFnDecl):
            fn.ret_ty = scope.expr(fn.ret_ty)
            fn.requires = [scope.expr(r) for r in fn.requires]
            fn.decreases = scope.expr(fn.decreases)
        else:
            if fn.ret is not None:
                fn.ret.ty = scope.expr(fn.ret.ty)
            post = scope.bind(fn.ret.name or 'result') if fn.ret else scope
            for cl in fn.contracts:
                if cl.kind in ('requires', 'ensures', 'reveal', 'decreases', 'stack'):
                    at = post if cl.kind == 'ensures' else scope
                    cl.items = [at.expr(e) for e in cl.items]
        if not isinstance(fn, FnType) and fn.body is not None:
            fn.body = scope.block(fn.body)
        return fn


def rewrite_names(it, aliases, local=None, *, linked=frozenset(), src='<ode>'):
    """Rewrite one declaration in place. The caller owns the copy."""
    scope = _Scope(src, local or {}, aliases, linked)
    for p in getattr(it, 'idx_params', ()):
        scope = scope.bind(p.name)
    if isinstance(it, ConstDecl):
        it.ty = scope.expr(it.ty)
        it.expr = scope.expr(it.expr)
    elif isinstance(it, TypeDecl):
        it.ty = scope.expr(it.ty)
    elif isinstance(it, StructDecl):
        for fd in it.fields:
            fd.ty = scope.expr(fd.ty)
    elif isinstance(it, (SpecFnDecl, FnDecl, InlineFnDecl)):
        for name, _ in getattr(it, 'gen_params', ()):
            scope = scope.bind(name)
        scope.function(it)
    return it


def _rewrite_item(item, new_name, self_map, super_map):
    item = copy.deepcopy(item)
    item.name = new_name
    if isinstance(item, FnDecl):
        item.is_override = False
    return rewrite_names(item, {'self': self_map, 'super': super_map})


def _check_no_return_in_loop(blk, in_loop, fn_name, src):
    for st in blk.stmts:
        if isinstance(st, ReturnStmt) and in_loop:
            raise Ode2ProtoErr(
                f"{src}: line {st.line}: `inline fn {fn_name}` cannot use `return` inside a runtime loop"
            )
        elif isinstance(st, IfStmt):
            _check_no_return_in_loop(st.then_blk, in_loop, fn_name, src)
            if isinstance(st.else_blk, IfStmt):
                _check_no_return_in_loop(Block(stmts=[st.else_blk], line=st.else_blk.line), in_loop, fn_name, src)
            elif isinstance(st.else_blk, Block):
                _check_no_return_in_loop(st.else_blk, in_loop, fn_name, src)
        elif isinstance(st, MatchStmt):
            for arm in st.arms:
                _check_no_return_in_loop(arm.body, in_loop, fn_name, src)
        elif isinstance(st, (ForStmt, WhileStmt)):
            _check_no_return_in_loop(st.body, True, fn_name, src)
        elif isinstance(st, (UnrollStmt, TargetBlockStmt)):
            _check_no_return_in_loop(st.body, in_loop, fn_name, src)
        elif isinstance(st, Block):
            _check_no_return_in_loop(st, in_loop, fn_name, src)


def resolve_prototypes(file_ast):
    """Compose all `module M = fix(M1 mix ... mix Base)` declarations into flat closed items.

    Enforces:
      - Valid `mixin M on Base` lineage.
      - Strict `override` annotations (no silent shadowing; no overriding missing members).
      - Contravariant `needs(...)`: an `override fn` cannot require ISA features beyond those
        declared on the `mixin`/`proto` capability header.
      - Compile-time open recursion (`self.m`) and `super.m` binding (0 runtime cost).
    """
    src = file_ast.src
    protos = {}
    mixins = {}
    modules = []
    plain_items = []
    for it in file_ast.items:
        if isinstance(it, ProtoDecl):
            if it.name in protos:
                raise Ode2ProtoErr(f"{src}: line {it.line}: duplicate `proto {it.name}`")
            protos[it.name] = it
        elif isinstance(it, MixinDecl):
            if it.name in mixins:
                raise Ode2ProtoErr(f"{src}: line {it.line}: duplicate `mixin {it.name}`")
            mixins[it.name] = it
        elif isinstance(it, ModuleDecl):
            modules.append(it)
        else:
            plain_items.append(it)

    if not modules:
        # Check standalone mixins/protos for obvious contravariant needs bugs even without `module fix`.
        for mx in mixins.values():
            mx_needs = set(mx.needs)
            base_needs = set(protos[mx.base].needs) if mx.base in protos else set()
            allowed = mx_needs | base_needs
            for it in mx.items:
                if isinstance(it, FnDecl):
                    extra = _member_needs(it) - allowed
                    if extra:
                        raise Ode2ProtoErr(
                            f"{src}: line {it.line}: `mixin {mx.name}` fn `{it.name}` requires "
                            f"`needs({', '.join(sorted(extra))})` not declared on `mixin {mx.name}` "
                            f"or base `{mx.base}` (violates contravariant `needs`)"
                        )
        return FileAst(uses=list(file_ast.uses), items=plain_items, src=src), {}

    plain_names = {_item_name(x) for x in plain_items if _item_name(x)}
    single_mod = len(modules) == 1
    out_items = list(plain_items)
    mod_member_maps = {}  # module_name -> {member: flat_name}

    for mod in modules:
        if not mod.chain:
            raise Ode2ProtoErr(f"{src}: line {mod.line}: empty `fix(...)` chain in `module {mod.name}`")
        base_nm = mod.chain[-1]
        if base_nm not in protos:
            raise Ode2ProtoErr(f"{src}: line {mod.line}: `module {mod.name}` base `{base_nm}` is not a `proto`")
        base = protos[base_nm]
        applied_names = {base_nm}
        allowed_needs = set(base.needs)

        # Validate mixins from right to left (innermost to outermost)
        mx_seq = []
        for mnm in reversed(mod.chain[:-1]):
            if mnm not in mixins:
                raise Ode2ProtoErr(f"{src}: line {mod.line}: `{mnm}` in `module {mod.name}` is not a `mixin`")
            mx = mixins[mnm]
            if mx.base not in applied_names:
                raise Ode2ProtoErr(
                    f"{src}: line {mx.line}: `mixin {mx.name} on {mx.base}` cannot apply before `{mx.base}`"
                )
            applied_names.add(mnm)
            mx_seq.append(mx)

        # Build member table: member_name -> (item, owner_name, super_entries)
        members = {}         # member_name -> item (latest)
        member_order = []    # preserve deterministic definition order
        super_items = []     # [(flat_super_name, item, super_map_snapshot)]
        super_map_per_item = {}  # id(item) -> dict(member -> flat_super_name)

        for it in base.items:
            nm = _item_name(it)
            if nm is None:
                continue
            if isinstance(it, FnDecl) and it.is_override:
                raise Ode2ProtoErr(f"{src}: line {it.line}: `proto {base.name}` member `{nm}` cannot be `override`")
            if isinstance(it, FnDecl):
                extra = _member_needs(it) - allowed_needs
                if extra:
                    raise Ode2ProtoErr(
                        f"{src}: line {it.line}: `proto {base.name}` fn `{nm}` requires "
                        f"`needs({', '.join(sorted(extra))})` not declared on `proto {base.name}`"
                    )
            if nm in members:
                raise Ode2ProtoErr(f"{src}: line {it.line}: duplicate member `{nm}` in `proto {base.name}`")
            members[nm] = it
            member_order.append(nm)
            super_map_per_item[id(it)] = {}

        for step_idx, mx in enumerate(mx_seq):
            allowed_needs.update(mx.needs)
            for it in mx.items:
                nm = _item_name(it)
                if nm is None:
                    continue
                if isinstance(it, FnDecl):
                    extra = _member_needs(it) - allowed_needs
                    if extra:
                        raise Ode2ProtoErr(
                            f"{src}: line {it.line}: `mixin {mx.name}` override `{nm}` requires "
                            f"`needs({', '.join(sorted(extra))})` not declared on `mixin {mx.name}` "
                            f"(violates contravariant `needs`)"
                        )
                is_ovr = isinstance(it, FnDecl) and it.is_override
                if nm in members:
                    if not is_ovr and isinstance(it, FnDecl):
                        raise Ode2ProtoErr(
                            f"{src}: line {it.line}: `mixin {mx.name}` redefines `{nm}` without `override`"
                        )
                    prev = members[nm]
                    sup_flat = f"__super_{mod.name}_{step_idx}_{nm}"
                    super_items.append((sup_flat, prev, super_map_per_item.get(id(prev), {})))
                    cur_smap = dict(super_map_per_item.get(id(prev), {}))
                    cur_smap[nm] = sup_flat
                    super_map_per_item[id(it)] = cur_smap
                    members[nm] = it
                else:
                    if is_ovr:
                        raise Ode2ProtoErr(
                            f"{src}: line {it.line}: `override fn {nm}` in `mixin {mx.name}` has no base member to override"
                        )
                    members[nm] = it
                    member_order.append(nm)
                    super_map_per_item[id(it)] = {}

        # Flat target names: bare when single module & no collision, else `Mod__member`
        self_map = {}
        for nm in member_order:
            self_map[nm] = nm if (single_mod and nm not in plain_names) else f"{mod.name}__{nm}"
        mod_member_maps[mod.name] = dict(self_map)

        # Emit super items first (topological order before overrides), then final fixed members.
        for sup_flat, prev_it, prev_smap in super_items:
            out_items.append(_rewrite_item(prev_it, sup_flat, self_map, prev_smap))
        for nm in member_order:
            it = members[nm]
            out_items.append(_rewrite_item(it, self_map[nm], self_map, super_map_per_item.get(id(it), {})))

    # Rewrite `Mod.member` references across all items to the flattened target name.
    if mod_member_maps:
        for it in out_items:
            rewrite_names(it, mod_member_maps)
    return FileAst(uses=list(file_ast.uses), items=out_items, src=src), mod_member_maps


# --- Definite Staging of `inline fn` & Higher-Order Lambdas ---

MAX_EXPANDED_STMTS = 8192


@dataclass
class _Expansion:
    serial: int = 0
    copies: int = 0

    def fresh(self, name, prefix='__inl'):
        self.serial += 1
        return f"{prefix}_{self.serial}_{name}"

    def reserve(self, count, line, src):
        # Empty templates can double at each level without emitting a
        # single statement. Bound copies before constructing their bodies.
        self.copies += count
        if self.copies > MAX_EXPANDED_STMTS:
            raise Ode2ProtoErr(f"{src}: line {line}: expansion exceeds {MAX_EXPANDED_STMTS} copies; "
                               "use a runtime loop or a callable function")

    def repeat(self, st, consts, src):
        lo = eval_const_int(st.lo, consts, src)
        hi = eval_const_int(st.hi, consts, src)
        if lo is None or hi is None:
            raise Ode2ProtoErr(f"{src}: line {st.line}: `unroll` requires constant bounds")
        self.reserve(max(0, hi - lo), st.line, src)
        for i in range(lo, hi):
            env = {st.var: IntLit(value=i, line=st.line)}
            yield _subst_block(st.body, env, {}, self, src)


def _subst_expr(expr, env, lam_env, counter, src):
    if expr is None:
        return None
    if isinstance(expr, IdentExpr):
        if expr.name in env:
            return copy.deepcopy(env[expr.name])
        return expr
    if isinstance(expr, CallExpr):
        args2 = [_subst_expr(a, env, lam_env, counter, src) for a in expr.args]
        callee = expr.callee
        if isinstance(callee, IdentExpr):
            if callee.name in lam_env:
                target = lam_env[callee.name]
                if isinstance(target, LambdaExpr):
                    return _inline_lambda_expr(target, args2, counter, src)
                callee = target
        else:
            callee = _subst_expr(callee, env, lam_env, counter, src)
        return CallExpr(callee=callee, args=args2, line=expr.line)
    if isinstance(expr, BinExpr):
        return BinExpr(op=expr.op, lhs=_subst_expr(expr.lhs, env, lam_env, counter, src), rhs=_subst_expr(expr.rhs, env, lam_env, counter, src), line=expr.line)
    if isinstance(expr, UnaryExpr):
        return UnaryExpr(op=expr.op, expr=_subst_expr(expr.expr, env, lam_env, counter, src), line=expr.line)
    if isinstance(expr, IndexExpr):
        return IndexExpr(base=_subst_expr(expr.base, env, lam_env, counter, src), idx=_subst_expr(expr.idx, env, lam_env, counter, src), line=expr.line)
    if isinstance(expr, SliceExpr):
        return SliceExpr(base=_subst_expr(expr.base, env, lam_env, counter, src), lo=_subst_expr(expr.lo, env, lam_env, counter, src), hi=_subst_expr(expr.hi, env, lam_env, counter, src), line=expr.line)
    if isinstance(expr, FieldExpr):
        return FieldExpr(base=_subst_expr(expr.base, env, lam_env, counter, src), field=expr.field, line=expr.line)
    if isinstance(expr, IfExpr):
        return IfExpr(
            cond=_subst_expr(expr.cond, env, lam_env, counter, src),
            then_blk=_subst_block(expr.then_blk, env, lam_env, counter, src),
            else_blk=(_subst_expr(expr.else_blk, env, lam_env, counter, src) if isinstance(expr.else_blk, IfExpr) else _subst_block(expr.else_blk, env, lam_env, counter, src)),
            line=expr.line,
        )
    if isinstance(expr, MatchExpr):
        return MatchExpr(
            scrutinee=_subst_expr(expr.scrutinee, env, lam_env, counter, src),
            arms=[
                MatchArm(
                    pats=[_subst_expr(p, env, lam_env, counter, src) for p in a.pats],
                    body=(_subst_block(a.body, env, lam_env, counter, src) if isinstance(a.body, Block) else _subst_expr(a.body, env, lam_env, counter, src)),
                    line=a.line,
                )
                for a in expr.arms
            ],
            line=expr.line,
        )
    if isinstance(expr, CompExpr):
        sub_env = {k: v for k, v in env.items() if k != expr.var}
        return CompExpr(body=_subst_expr(expr.body, sub_env, lam_env, counter, src), var=expr.var, lo=_subst_expr(expr.lo, env, lam_env, counter, src), hi=_subst_expr(expr.hi, env, lam_env, counter, src), line=expr.line)
    if isinstance(expr, ListExpr):
        return ListExpr(elems=[_subst_expr(e, env, lam_env, counter, src) for e in expr.elems], line=expr.line)
    if isinstance(expr, WithExpr):
        return WithExpr(
            base=_subst_expr(expr.base, env, lam_env, counter, src),
            puts=[(_subst_expr(k, env, lam_env, counter, src), _subst_expr(v, env, lam_env, counter, src)) for k, v in expr.puts],
            line=expr.line,
        )
    if isinstance(expr, StructLitExpr):
        return StructLitExpr(name=expr.name, fields=[(k, _subst_expr(v, env, lam_env, counter, src)) for k, v in expr.fields], line=expr.line)
    if isinstance(expr, RefExpr):
        return RefExpr(mode=expr.mode, expr=_subst_expr(expr.expr, env, lam_env, counter, src), line=expr.line)
    if isinstance(expr, OldExpr):
        return OldExpr(expr=_subst_expr(expr.expr, env, lam_env, counter, src), line=expr.line)
    if isinstance(expr, LambdaExpr):
        bound = {p.name for p in expr.params}
        sub_env = {k: v for k, v in env.items() if k not in bound}
        sub_lam = {k: v for k, v in lam_env.items() if k not in bound}
        return LambdaExpr(params=expr.params, ret=expr.ret, contracts=expr.contracts, body=_subst_block(expr.body, sub_env, sub_lam, counter, src), line=expr.line)
    return expr


def _inline_lambda_expr(lam, args, counter, src):
    if len(args) != len(lam.params):
        raise Ode2ProtoErr(f"{src}: line {lam.line}: lambda expects {len(lam.params)} arguments, got {len(args)}")
    if lam.body.stmts:
        # Multi-statement lambda returning a value will be expanded at statement level
        raise Ode2ProtoErr(f"{src}: line {lam.line}: multi-statement lambda must be bound directly in a statement")
    if lam.body.tail_expr is None:
        raise Ode2ProtoErr(f"{src}: line {lam.line}: lambda used as value has no return expression")
    counter.reserve(1, lam.line, src)
    sub_env = {p.name: a for p, a in zip(lam.params, args)}
    return _subst_expr(lam.body.tail_expr, sub_env, {}, counter, src)


def subst_type(ty, env, src):
    """The same index substitution for an alias, a template or a repeated block."""
    if ty is None or not env:
        return ty
    def inner(t): return subst_type(t, env, src)
    def value(e): return _subst_expr(e, env, {}, _Expansion(), src)
    if isinstance(ty, TypeRef):
        return replace(ty, base=inner(ty.base))
    if isinstance(ty, IntType):
        return replace(ty, lo=value(ty.lo), hi=value(ty.hi))
    if isinstance(ty, ArrayType):
        return replace(ty, elem=inner(ty.elem), length=value(ty.length))
    if isinstance(ty, SliceType):
        return replace(ty, elem=inner(ty.elem))
    if isinstance(ty, RefType):
        return replace(ty, inner=inner(ty.inner), exit_type=inner(ty.exit_type))
    if isinstance(ty, NamedType):
        return replace(ty, idx_args=[value(a) for a in ty.idx_args])
    if isinstance(ty, PredType):
        outer = {k: v for k, v in env.items() if k != ty.var}
        return replace(ty, base=inner(ty.base), pred=_subst_expr(ty.pred, outer, {}, _Expansion(), src))
    return ty


def _subst_stmt(st, env, lam_env, counter, src):
    if isinstance(st, LetStmt):
        return replace(st, ty=subst_type(st.ty, env, src), expr=_subst_expr(st.expr, env, lam_env, counter, src))
    if isinstance(st, VarStmt):
        return replace(st, ty=subst_type(st.ty, env, src), init=_subst_expr(st.init, env, lam_env, counter, src))
    if isinstance(st, AssignStmt):
        return AssignStmt(target=_subst_expr(st.target, env, lam_env, counter, src), expr=_subst_expr(st.expr, env, lam_env, counter, src), line=st.line)
    if isinstance(st, ExprStmt):
        return ExprStmt(expr=_subst_expr(st.expr, env, lam_env, counter, src), line=st.line)
    if isinstance(st, IfStmt):
        eb = _subst_stmt(st.else_blk, env, lam_env, counter, src) if isinstance(st.else_blk, IfStmt) else (_subst_block(st.else_blk, env, lam_env, counter, src) if isinstance(st.else_blk, Block) else None)
        return IfStmt(cond=_subst_expr(st.cond, env, lam_env, counter, src), then_blk=_subst_block(st.then_blk, env, lam_env, counter, src), else_blk=eb, line=st.line)
    if isinstance(st, MatchStmt):
        return MatchStmt(
            scrutinee=_subst_expr(st.scrutinee, env, lam_env, counter, src),
            arms=[
                MatchArm(
                    pats=[_subst_expr(p, env, lam_env, counter, src) for p in a.pats],
                    body=_subst_block(a.body, env, lam_env, counter, src),
                    line=a.line,
                )
                for a in st.arms
            ],
            line=st.line,
        )
    if isinstance(st, ForStmt):
        sub_e = {k: v for k, v in env.items() if k != st.var}
        return ForStmt(var=st.var, lo=_subst_expr(st.lo, env, lam_env, counter, src), hi=_subst_expr(st.hi, env, lam_env, counter, src), step=st.step, invariants=[_subst_expr(e, sub_e, lam_env, counter, src) for e in st.invariants], decreases=_subst_expr(st.decreases, sub_e, lam_env, counter, src), body=_subst_block(st.body, sub_e, lam_env, counter, src), line=st.line)
    if isinstance(st, WhileStmt):
        return WhileStmt(cond=_subst_expr(st.cond, env, lam_env, counter, src), invariants=[_subst_expr(e, env, lam_env, counter, src) for e in st.invariants], decreases=_subst_expr(st.decreases, env, lam_env, counter, src), body=_subst_block(st.body, env, lam_env, counter, src), line=st.line)
    if isinstance(st, UnrollStmt):
        sub_e = {k: v for k, v in env.items() if k != st.var}
        return UnrollStmt(var=st.var, lo=_subst_expr(st.lo, env, lam_env, counter, src), hi=_subst_expr(st.hi, env, lam_env, counter, src), body=_subst_block(st.body, sub_e, lam_env, counter, src), line=st.line)
    if isinstance(st, JoinStmt):
        return JoinStmt(invariants=[_subst_expr(e, env, lam_env, counter, src) for e in st.invariants], line=st.line)
    if isinstance(st, ReturnStmt):
        return ReturnStmt(expr=_subst_expr(st.expr, env, lam_env, counter, src), line=st.line)
    if isinstance(st, TargetBlockStmt):
        return replace(st, body=_subst_block(st.body, env, lam_env, counter, src))
    if isinstance(st, Block):
        return _subst_block(st, env, lam_env, counter, src)
    return st


def _subst_block(blk, env, lam_env, counter, src, hygienic=False):
    cur_env = dict(env)
    out_stmts = []
    for st in blk.stmts:
        st2 = _subst_stmt(st, cur_env, lam_env, counter, src)
        # Both the type and the initializer see the preceding bindings.
        if isinstance(st, (LetStmt, VarStmt)):
            if hygienic:
                st2.name = counter.fresh(st.name)
                cur_env[st.name] = IdentExpr(name=st2.name, line=st.line)
            else:
                cur_env.pop(st.name, None)
        out_stmts.append(st2)
    tail2 = _subst_expr(blk.tail_expr, cur_env, lam_env, counter, src)
    return Block(stmts=out_stmts, tail_expr=tail2, line=blk.line)


def _fold_const_stmts(stmts, consts):
    """Select constant branches before expanding their template calls."""
    out = []
    for st in stmts:
        if isinstance(st, IfStmt):
            cv = eval_const_int(st.cond, consts)
            if cv is not None:
                arm = st.then_blk if cv else st.else_blk
                if isinstance(arm, IfStmt):
                    out.extend(_fold_const_stmts([arm], consts))
                elif isinstance(arm, Block):
                    out.append(replace(arm, stmts=_fold_const_stmts(arm.stmts, consts)))
                continue
        out.append(st)
    return out


def _template_body(body, name, target, fn_needs, src):
    """A set of complete target alternatives supplies one template body."""
    if not body.stmts or not all(isinstance(s, TargetBlockStmt) for s in body.stmts):
        return body
    arms = (s for s in body.stmts if s.arch == target and set(s.needs).issubset(fn_needs))
    best = max(arms, key=lambda s: len(s.needs), default=None)
    if best is None:
        raise Ode2ProtoErr(f"{src}: line {body.line}: no `for {target}` body of `inline fn {name}` "
                           "matches the caller's declared processor features")
    return replace(body, stmts=best.body.stmts)


def _template_exit(blk, name, counter, src):
    """A selected return supplies the template result, never a caller exit."""
    for i, st in enumerate(blk.stmts):
        if isinstance(st, ReturnStmt):
            return Block(blk.stmts[:i], st.expr, blk.line)
        if isinstance(st, Block):
            prefix = _template_exit(st, name, counter, src)
            if prefix is not None:
                # Its result may refer to a local of this particular copy.
                lifted = _subst_block(prefix, {}, {}, counter, src, hygienic=True)
                return Block(blk.stmts[:i] + lifted.stmts, lifted.tail_expr, blk.line)
        elif isinstance(st, (IfStmt, MatchStmt)) and any(isinstance(node, ReturnStmt) for node in syntax_nodes(st)):
            raise Ode2ProtoErr(f"{src}: line {st.line}: `inline fn {name}` cannot return from a runtime branch; "
                               "assign the result in the branch and return once after it")
    return None


def _expand_inline_call(inl, args, inlines, counter, src, line, depth, consts=None, target=None, fn_needs=()):
    if depth > 32:
        raise Ode2ProtoErr(f"{src}: line {inl.line}: `inline fn {inl.name}` expansion exceeded depth 32 (possible recursion)")
    if len(args) != len(inl.params):
        raise Ode2ProtoErr(f"{src}: line {inl.line}: `inline fn {inl.name}` expects {len(inl.params)} args, got {len(args)}")
    counter.reserve(1, line, src)
    consts = consts or {}
    val_env = {}
    lam_env = {}
    preamble = []
    for p, a in zip(inl.params, args):
        if isinstance(a, LambdaExpr):
            lam_env[p.name] = a
        elif isinstance(p.ty.base, FnType) and isinstance(a, IdentExpr):
            # The argument names a function. Preserve the target through
            # staging; a named template expands at the call like any other.
            lam_env[p.name] = a
        elif isinstance(p.ty.base, RefType):
            want_m = p.ty.base.mode
            if isinstance(a, RefExpr):
                got_m = a.mode
                if want_m in ("out", "mut") and got_m != want_m:
                    raise Ode2ProtoErr(
                        f"{src}: line {a.line}: cannot pass `{got_m}` argument to `{want_m}` parameter `{p.name}` of `inline fn {inl.name}`"
                    )
                if want_m == "ref" and got_m == "out":
                    raise Ode2ProtoErr(
                        f"{src}: line {a.line}: cannot pass write-only `out` argument to read-only parameter `{p.name}` of `inline fn {inl.name}`"
                    )
                val_env[p.name] = a.expr
            else:
                val_env[p.name] = a
        elif isinstance(p.ty.base, (ArrayType, SliceType)):
            if isinstance(a, RefExpr):
                if a.mode == "out":
                    raise Ode2ProtoErr(
                        f"{src}: line {a.line}: cannot pass write-only `out` argument to read-only parameter `{p.name}` of `inline fn {inl.name}`"
                    )
                val_env[p.name] = a.expr
            else:
                val_env[p.name] = a
        elif p.comptime:
            cv = eval_const_int(a, consts, src)
            val_env[p.name] = IntLit(value=cv, line=a.line) if cv is not None else a
        elif isinstance(a, (IntLit, BoolLit, IdentExpr, RefExpr)):
            val_env[p.name] = a
        else:
            tmp = counter.fresh(p.name, '__inl_arg')
            preamble.append(LetStmt(name=tmp, ty=p.ty, expr=a, line=a.line))
            val_env[p.name] = IdentExpr(name=tmp, line=a.line)
    for arg in preamble:
        arg.ty = subst_type(arg.ty, val_env, src)
    body = inl.body
    if getattr(inl, '_src', src) != src:
        # An imported template expands into the caller's instruction map.
        # Its own line numbers would identify unrelated lines in the caller.
        body = copy.deepcopy(body)
        for node in syntax_nodes(body):
            if hasattr(node, 'line'):
                node.line = line
    chosen = _template_body(body, inl.name, target, fn_needs, src)
    blk = _subst_block(chosen, val_env, lam_env, counter, src, hygienic=True)
    blk = Block(stmts=_fold_const_stmts(blk.stmts, consts), tail_expr=blk.tail_expr, line=blk.line)
    blk2 = _expand_block(blk, inlines, counter, src, depth + 1, consts=consts, target=target, fn_needs=fn_needs)
    result = _template_exit(blk2, inl.name, counter, src) or blk2
    if inl.ret is not None and result.tail_expr is None:
        raise Ode2ProtoErr(f"{src}: line {line}: `inline fn {inl.name}` declares a result; "
                           "supply it with `return EXPR` or a final expression")
    if inl.ret is None and result.tail_expr is not None:
        raise Ode2ProtoErr(f"{src}: line {line}: `inline fn {inl.name}` declares no result; "
                           "use a bare `return` or declare the result type")
    return preamble + result.stmts, result.tail_expr


def _expand_expr_hoist(expr, inlines, counter, src, depth, hoisted, consts=None, target=None, fn_needs=(), *, statement=False):
    if expr is None:
        return None
    if isinstance(expr, CallExpr):
        new_args = [_expand_expr_hoist(a, inlines, counter, src, depth, hoisted, consts, target, fn_needs) for a in expr.args]
        if isinstance(expr.callee, IdentExpr) and expr.callee.name in inlines:
            inl = inlines[expr.callee.name]
            stmts, ret_expr = _expand_inline_call(inl, new_args, inlines, counter, src, expr.line, depth, consts=consts, target=target, fn_needs=fn_needs)
            hoisted.extend(stmts)
            if ret_expr is None and not statement:
                raise Ode2ProtoErr(
                    f"{src}: line {expr.line}: void `inline fn {inl.name}` (declared at line {inl.line}) used as a value "
                    f"(call it as a standalone statement instead)"
                )
            return ret_expr
        return CallExpr(callee=_expand_expr_hoist(expr.callee, inlines, counter, src, depth, hoisted, consts, target, fn_needs), args=new_args, line=expr.line)
    if isinstance(expr, BinExpr):
        return BinExpr(op=expr.op, lhs=_expand_expr_hoist(expr.lhs, inlines, counter, src, depth, hoisted, consts, target, fn_needs), rhs=_expand_expr_hoist(expr.rhs, inlines, counter, src, depth, hoisted, consts, target, fn_needs), line=expr.line)
    if isinstance(expr, UnaryExpr):
        return UnaryExpr(op=expr.op, expr=_expand_expr_hoist(expr.expr, inlines, counter, src, depth, hoisted, consts, target, fn_needs), line=expr.line)
    if isinstance(expr, IndexExpr):
        return IndexExpr(base=_expand_expr_hoist(expr.base, inlines, counter, src, depth, hoisted, consts, target, fn_needs), idx=_expand_expr_hoist(expr.idx, inlines, counter, src, depth, hoisted, consts, target, fn_needs), line=expr.line)
    if isinstance(expr, FieldExpr):
        return FieldExpr(base=_expand_expr_hoist(expr.base, inlines, counter, src, depth, hoisted, consts, target, fn_needs), field=expr.field, line=expr.line)
    if isinstance(expr, RefExpr):
        return RefExpr(mode=expr.mode, expr=_expand_expr_hoist(expr.expr, inlines, counter, src, depth, hoisted, consts, target, fn_needs), line=expr.line)
    return expr


def _expand_block(blk, inlines, counter, src, depth=0, consts=None, target=None, fn_needs=()):
    out = []

    def expand(e, *, statement=False, repeated=False):
        # A loop test runs again on each visit. Do not lift any work
        # from the test into the block that precedes the loop.
        prefix = [] if repeated else out
        value = _expand_expr_hoist(e, inlines, counter, src, depth, prefix, consts, target, fn_needs,
                                   statement=statement)
        if repeated and prefix:
            raise Ode2ProtoErr(f"{src}: line {e.line}: a repeated loop test cannot expand to statements; "
                               "use an expression here and write the repeated work inside the loop")
        return value

    def block(b):
        return _expand_block(b, inlines, counter, src, depth, consts, target, fn_needs)

    for st in blk.stmts:
        if isinstance(st, (LetStmt, ReturnStmt)):
            out.append(replace(st, expr=expand(st.expr)))
        elif isinstance(st, VarStmt):
            out.append(replace(st, init=expand(st.init)))
        elif isinstance(st, AssignStmt):
            out.append(replace(st, target=expand(st.target), expr=expand(st.expr)))
        elif isinstance(st, ExprStmt):
            value = expand(st.expr, statement=True)
            if value is not None:
                out.append(replace(st, expr=value))
        elif isinstance(st, IfStmt):
            # An else-if test can expand to local bindings AND an if.
            other = st.else_blk
            if isinstance(other, IfStmt):
                other = Block([other], line=other.line)
            out.append(replace(st, cond=expand(st.cond), then_blk=block(st.then_blk),
                               else_blk=block(other) if other is not None else None))
        elif isinstance(st, MatchStmt):
            out.append(replace(
                st,
                arms=[replace(a, body=block(a.body)) for a in st.arms],
            ))
        elif isinstance(st, ForStmt):
            out.append(replace(st, lo=expand(st.lo), hi=expand(st.hi, repeated=True), body=block(st.body)))
        elif isinstance(st, WhileStmt):
            out.append(replace(st, cond=expand(st.cond, repeated=True), body=block(st.body)))
        elif isinstance(st, UnrollStmt):
            # A copy has its own lexical scope. Bind the index before
            # template calls, local sizes and type bounds are resolved.
            for body in counter.repeat(st, consts, src):
                body.stmts = _fold_const_stmts(body.stmts, consts)
                out.append(block(body))
        elif isinstance(st, TargetBlockStmt):
            if depth:
                # A target block among portable template statements has
                # lexical scope. Its return belongs to this expansion.
                if st.arch != target:
                    continue
                if not set(st.needs).issubset(fn_needs):
                    raise Ode2ProtoErr(f"{src}: line {st.line}: `for {target}` inside a template "
                                       "requires features not declared by the caller")
                arm = replace(st.body, stmts=_fold_const_stmts(st.body.stmts, consts))
                out.append(block(arm))
            else:
                sub_needs = set(fn_needs) | set(st.needs)
                body = _expand_block(st.body, inlines, _Expansion(), src, depth, consts, st.arch, sub_needs)
                out.append(replace(st, body=body))
        elif isinstance(st, Block):
            out.append(block(st))
        else:
            out.append(st)
    tail = expand(blk.tail_expr)
    return replace(blk, stmts=out, tail_expr=tail)


def stage_file(file_ast, target=None):
    """Run all definite compile-time staging passes:
      1. `proto` / `mixin` / `fix` composition (contravariant `needs`, open `self`/`super`).
      2. Expand struct member functions to static functions (`Struct__method` + dot-call map).
      3. Check and expand all `inline fn` calls (including higher-order lambdas, `comptime`, and target blocks).
    Returns a flat `FileAst` ready for typechecking (`ode2_type.py`)."""
    flat_ast, mod_maps = resolve_prototypes(file_ast)
    src = flat_ast.src

    consts = {}
    inlines = {}
    items_no_inlines = []
    for it in flat_ast.items:
        if isinstance(it, ConstDecl):
            cv = eval_const_int(it.expr, consts, src)
            if cv is not None:
                consts[it.name] = cv
            items_no_inlines.append(it)
        elif isinstance(it, InlineFnDecl):
            _check_no_return_in_loop(it.body, False, it.name, src)
            inlines[it.name] = it
        else:
            items_no_inlines.append(it)

    needs_targets = target is None and any(isinstance(s, TargetBlockStmt)
                                          for t in inlines.values() for s in syntax_nodes(t.body))
    for it in items_no_inlines:
        if isinstance(it, FnDecl):
            fn_needs = _fn_needs(it)
            fn_src = getattr(it, '_src', src)
            explicit = all(isinstance(s, (TargetBlockStmt, AsmBlockStmt)) for s in it.body.stmts)
            if needs_targets and not explicit:
                arms = []
                for arch in ("x86_64", "arm64"):
                    body = _expand_block(copy.deepcopy(it.body), inlines, _Expansion(), fn_src,
                                         consts=consts, target=arch, fn_needs=fn_needs)
                    arms.append(TargetBlockStmt(arch=arch, body=body, line=it.line))
                it.body = Block(stmts=arms, line=it.line)
            else:
                it.body = _expand_block(it.body, inlines, _Expansion(), fn_src,
                                        consts=consts, target=target, fn_needs=fn_needs)
        elif isinstance(it, StructDecl):
            for m in it.methods:
                if isinstance(m, FnDecl):
                    m.body = _expand_block(m.body, inlines, _Expansion(), src,
                                           consts=consts, target=target, fn_needs=_fn_needs(m))

    return FileAst(uses=flat_ast.uses, items=items_no_inlines, src=src), mod_maps
