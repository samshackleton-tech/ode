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
from dataclasses import dataclass, replace
from ode2_parse import (
    FileAst, ConstDecl, TypeDecl, StructDecl, SpecFnDecl, InlineFnDecl, FnDecl, syntax_nodes,
    ProtoDecl, MixinDecl, ModuleDecl, ContractClause, Param, RetSpec,
    TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType, FnType,
    Block, LetStmt, VarStmt, AssignStmt, ExprStmt, IfStmt, ForStmt, WhileStmt, UnrollStmt,
    JoinStmt, BreakStmt, ContinueStmt, ReturnStmt, DropStmt, TargetBlockStmt, AsmBlockStmt,
    IntLit, BoolLit, StrLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr,
    FieldExpr, IfExpr, CompExpr, ListExpr, StructLitExpr, RefExpr, OldExpr, LambdaExpr,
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


def _rewrite_self_super_expr(expr, self_map, super_map):
    if expr is None:
        return None
    if isinstance(expr, FieldExpr):
        if isinstance(expr.base, IdentExpr):
            if expr.base.name == "self" and expr.field in self_map:
                return IdentExpr(name=self_map[expr.field], line=expr.line)
            if expr.base.name == "super" and expr.field in super_map:
                return IdentExpr(name=super_map[expr.field], line=expr.line)
        return FieldExpr(base=_rewrite_self_super_expr(expr.base, self_map, super_map), field=expr.field, line=expr.line)
    if isinstance(expr, CallExpr):
        return CallExpr(
            callee=_rewrite_self_super_expr(expr.callee, self_map, super_map),
            args=[_rewrite_self_super_expr(a, self_map, super_map) for a in expr.args],
            line=expr.line,
        )
    if isinstance(expr, BinExpr):
        return BinExpr(op=expr.op, lhs=_rewrite_self_super_expr(expr.lhs, self_map, super_map), rhs=_rewrite_self_super_expr(expr.rhs, self_map, super_map), line=expr.line)
    if isinstance(expr, UnaryExpr):
        return UnaryExpr(op=expr.op, expr=_rewrite_self_super_expr(expr.expr, self_map, super_map), line=expr.line)
    if isinstance(expr, IndexExpr):
        return IndexExpr(base=_rewrite_self_super_expr(expr.base, self_map, super_map), idx=_rewrite_self_super_expr(expr.idx, self_map, super_map), line=expr.line)
    if isinstance(expr, SliceExpr):
        return SliceExpr(base=_rewrite_self_super_expr(expr.base, self_map, super_map), lo=_rewrite_self_super_expr(expr.lo, self_map, super_map), hi=_rewrite_self_super_expr(expr.hi, self_map, super_map), line=expr.line)
    if isinstance(expr, IfExpr):
        return IfExpr(
            cond=_rewrite_self_super_expr(expr.cond, self_map, super_map),
            then_blk=_rewrite_self_super_block(expr.then_blk, self_map, super_map),
            else_blk=(_rewrite_self_super_expr(expr.else_blk, self_map, super_map) if isinstance(expr.else_blk, IfExpr) else _rewrite_self_super_block(expr.else_blk, self_map, super_map)),
            line=expr.line,
        )
    if isinstance(expr, CompExpr):
        return CompExpr(body=_rewrite_self_super_expr(expr.body, self_map, super_map), var=expr.var, lo=_rewrite_self_super_expr(expr.lo, self_map, super_map), hi=_rewrite_self_super_expr(expr.hi, self_map, super_map), line=expr.line)
    if isinstance(expr, ListExpr):
        return ListExpr(elems=[_rewrite_self_super_expr(e, self_map, super_map) for e in expr.elems], line=expr.line)
    if isinstance(expr, StructLitExpr):
        return StructLitExpr(name=expr.name, fields=[(k, _rewrite_self_super_expr(v, self_map, super_map)) for k, v in expr.fields], line=expr.line)
    if isinstance(expr, RefExpr):
        return RefExpr(mode=expr.mode, expr=_rewrite_self_super_expr(expr.expr, self_map, super_map), line=expr.line)
    if isinstance(expr, OldExpr):
        return OldExpr(expr=_rewrite_self_super_expr(expr.expr, self_map, super_map), line=expr.line)
    if isinstance(expr, LambdaExpr):
        return LambdaExpr(
            params=expr.params, ret=expr.ret,
            contracts=[_rewrite_self_super_clause(c, self_map, super_map) for c in expr.contracts],
            body=_rewrite_self_super_block(expr.body, self_map, super_map), line=expr.line,
        )
    return expr


def _rewrite_self_super_clause(cl, self_map, super_map):
    if cl.kind in ("requires", "ensures", "decreases", "reveal", "stack"):
        return ContractClause(kind=cl.kind, items=[_rewrite_self_super_expr(e, self_map, super_map) for e in cl.items], line=cl.line)
    return cl


def _rewrite_self_super_stmt(st, self_map, super_map):
    if isinstance(st, LetStmt):
        return LetStmt(name=st.name, ty=st.ty, expr=_rewrite_self_super_expr(st.expr, self_map, super_map), storage=st.storage, line=st.line)
    if isinstance(st, VarStmt):
        return VarStmt(name=st.name, ty=st.ty, init=_rewrite_self_super_expr(st.init, self_map, super_map), storage=st.storage, line=st.line)
    if isinstance(st, AssignStmt):
        return AssignStmt(target=_rewrite_self_super_expr(st.target, self_map, super_map), expr=_rewrite_self_super_expr(st.expr, self_map, super_map), line=st.line)
    if isinstance(st, ExprStmt):
        return ExprStmt(expr=_rewrite_self_super_expr(st.expr, self_map, super_map), line=st.line)
    if isinstance(st, IfStmt):
        eb = None
        if isinstance(st.else_blk, IfStmt):
            eb = _rewrite_self_super_stmt(st.else_blk, self_map, super_map)
        elif isinstance(st.else_blk, Block):
            eb = _rewrite_self_super_block(st.else_blk, self_map, super_map)
        return IfStmt(cond=_rewrite_self_super_expr(st.cond, self_map, super_map), then_blk=_rewrite_self_super_block(st.then_blk, self_map, super_map), else_blk=eb, line=st.line)
    if isinstance(st, ForStmt):
        return ForStmt(
            var=st.var, lo=_rewrite_self_super_expr(st.lo, self_map, super_map), hi=_rewrite_self_super_expr(st.hi, self_map, super_map),
            step=st.step, invariants=[_rewrite_self_super_expr(e, self_map, super_map) for e in st.invariants],
            decreases=_rewrite_self_super_expr(st.decreases, self_map, super_map),
            body=_rewrite_self_super_block(st.body, self_map, super_map), line=st.line,
        )
    if isinstance(st, WhileStmt):
        return WhileStmt(
            cond=_rewrite_self_super_expr(st.cond, self_map, super_map),
            invariants=[_rewrite_self_super_expr(e, self_map, super_map) for e in st.invariants],
            decreases=_rewrite_self_super_expr(st.decreases, self_map, super_map),
            body=_rewrite_self_super_block(st.body, self_map, super_map), line=st.line,
        )
    if isinstance(st, UnrollStmt):
        return UnrollStmt(var=st.var, lo=_rewrite_self_super_expr(st.lo, self_map, super_map), hi=_rewrite_self_super_expr(st.hi, self_map, super_map), body=_rewrite_self_super_block(st.body, self_map, super_map), line=st.line)
    if isinstance(st, JoinStmt):
        return JoinStmt(invariants=[_rewrite_self_super_expr(e, self_map, super_map) for e in st.invariants], line=st.line)
    if isinstance(st, ReturnStmt):
        return ReturnStmt(expr=_rewrite_self_super_expr(st.expr, self_map, super_map), line=st.line)
    if isinstance(st, TargetBlockStmt):
        return TargetBlockStmt(arch=st.arch, body=_rewrite_self_super_block(st.body, self_map, super_map), line=st.line)
    if isinstance(st, Block):
        return _rewrite_self_super_block(st, self_map, super_map)
    return st


def _rewrite_self_super_block(blk, self_map, super_map):
    return Block(
        stmts=[_rewrite_self_super_stmt(s, self_map, super_map) for s in blk.stmts],
        tail_expr=_rewrite_self_super_expr(blk.tail_expr, self_map, super_map),
        line=blk.line,
    )


def _rewrite_item(item, new_name, self_map, super_map):
    item = copy.deepcopy(item)
    item.name = new_name
    if isinstance(item, ConstDecl):
        item.expr = _rewrite_self_super_expr(item.expr, self_map, super_map)
    elif isinstance(item, SpecFnDecl):
        item.requires = [_rewrite_self_super_expr(e, self_map, super_map) for e in item.requires]
        item.decreases = _rewrite_self_super_expr(item.decreases, self_map, super_map)
        item.body = _rewrite_self_super_block(item.body, self_map, super_map)
    elif isinstance(item, InlineFnDecl):
        item.contracts = [_rewrite_self_super_clause(c, self_map, super_map) for c in item.contracts]
        item.body = _rewrite_self_super_block(item.body, self_map, super_map)
    elif isinstance(item, FnDecl):
        item.is_override = False
        item.contracts = [_rewrite_self_super_clause(c, self_map, super_map) for c in item.contracts]
        item.body = _rewrite_self_super_block(item.body, self_map, super_map)
    return item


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
                    extra = _fn_needs(it) - allowed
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
            allowed_needs |= set(mx.needs)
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
                extra = _fn_needs(it) - set(base.needs)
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
            mx_allowed = set(base.needs) | set(mx.needs)
            for prev_mx in mx_seq[:step_idx]:
                mx_allowed |= set(prev_mx.needs)
            for it in mx.items:
                nm = _item_name(it)
                if nm is None:
                    continue
                if isinstance(it, FnDecl):
                    extra = _fn_needs(it) - mx_allowed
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
        out_items = [_rewrite_mod_refs_item(it, mod_member_maps) for it in out_items]
    return FileAst(uses=list(file_ast.uses), items=out_items, src=src), mod_member_maps


def _rewrite_mod_refs_expr(expr, mod_maps):
    if expr is None:
        return None
    if isinstance(expr, FieldExpr):
        if isinstance(expr.base, IdentExpr) and expr.base.name in mod_maps:
            mm = mod_maps[expr.base.name]
            if expr.field in mm:
                return IdentExpr(name=mm[expr.field], line=expr.line)
        return FieldExpr(base=_rewrite_mod_refs_expr(expr.base, mod_maps), field=expr.field, line=expr.line)
    if isinstance(expr, CallExpr):
        return CallExpr(callee=_rewrite_mod_refs_expr(expr.callee, mod_maps), args=[_rewrite_mod_refs_expr(a, mod_maps) for a in expr.args], line=expr.line)
    if isinstance(expr, BinExpr):
        return BinExpr(op=expr.op, lhs=_rewrite_mod_refs_expr(expr.lhs, mod_maps), rhs=_rewrite_mod_refs_expr(expr.rhs, mod_maps), line=expr.line)
    if isinstance(expr, UnaryExpr):
        return UnaryExpr(op=expr.op, expr=_rewrite_mod_refs_expr(expr.expr, mod_maps), line=expr.line)
    if isinstance(expr, IndexExpr):
        return IndexExpr(base=_rewrite_mod_refs_expr(expr.base, mod_maps), idx=_rewrite_mod_refs_expr(expr.idx, mod_maps), line=expr.line)
    if isinstance(expr, SliceExpr):
        return SliceExpr(base=_rewrite_mod_refs_expr(expr.base, mod_maps), lo=_rewrite_mod_refs_expr(expr.lo, mod_maps), hi=_rewrite_mod_refs_expr(expr.hi, mod_maps), line=expr.line)
    if isinstance(expr, IfExpr):
        return IfExpr(
            cond=_rewrite_mod_refs_expr(expr.cond, mod_maps),
            then_blk=_rewrite_mod_refs_block(expr.then_blk, mod_maps),
            else_blk=(_rewrite_mod_refs_expr(expr.else_blk, mod_maps) if isinstance(expr.else_blk, IfExpr) else _rewrite_mod_refs_block(expr.else_blk, mod_maps)),
            line=expr.line,
        )
    if isinstance(expr, CompExpr):
        return CompExpr(body=_rewrite_mod_refs_expr(expr.body, mod_maps), var=expr.var, lo=_rewrite_mod_refs_expr(expr.lo, mod_maps), hi=_rewrite_mod_refs_expr(expr.hi, mod_maps), line=expr.line)
    if isinstance(expr, ListExpr):
        return ListExpr(elems=[_rewrite_mod_refs_expr(e, mod_maps) for e in expr.elems], line=expr.line)
    if isinstance(expr, StructLitExpr):
        return StructLitExpr(name=expr.name, fields=[(k, _rewrite_mod_refs_expr(v, mod_maps)) for k, v in expr.fields], line=expr.line)
    if isinstance(expr, RefExpr):
        return RefExpr(mode=expr.mode, expr=_rewrite_mod_refs_expr(expr.expr, mod_maps), line=expr.line)
    if isinstance(expr, OldExpr):
        return OldExpr(expr=_rewrite_mod_refs_expr(expr.expr, mod_maps), line=expr.line)
    return expr


def _rewrite_mod_refs_stmt(st, mod_maps):
    if isinstance(st, LetStmt):
        return LetStmt(name=st.name, ty=st.ty, expr=_rewrite_mod_refs_expr(st.expr, mod_maps), storage=st.storage, line=st.line)
    if isinstance(st, VarStmt):
        return VarStmt(name=st.name, ty=st.ty, init=_rewrite_mod_refs_expr(st.init, mod_maps), storage=st.storage, line=st.line)
    if isinstance(st, AssignStmt):
        return AssignStmt(target=_rewrite_mod_refs_expr(st.target, mod_maps), expr=_rewrite_mod_refs_expr(st.expr, mod_maps), line=st.line)
    if isinstance(st, ExprStmt):
        return ExprStmt(expr=_rewrite_mod_refs_expr(st.expr, mod_maps), line=st.line)
    if isinstance(st, IfStmt):
        eb = _rewrite_mod_refs_stmt(st.else_blk, mod_maps) if isinstance(st.else_blk, IfStmt) else (_rewrite_mod_refs_block(st.else_blk, mod_maps) if isinstance(st.else_blk, Block) else None)
        return IfStmt(cond=_rewrite_mod_refs_expr(st.cond, mod_maps), then_blk=_rewrite_mod_refs_block(st.then_blk, mod_maps), else_blk=eb, line=st.line)
    if isinstance(st, ForStmt):
        return ForStmt(var=st.var, lo=_rewrite_mod_refs_expr(st.lo, mod_maps), hi=_rewrite_mod_refs_expr(st.hi, mod_maps), step=st.step, invariants=[_rewrite_mod_refs_expr(e, mod_maps) for e in st.invariants], decreases=_rewrite_mod_refs_expr(st.decreases, mod_maps), body=_rewrite_mod_refs_block(st.body, mod_maps), line=st.line)
    if isinstance(st, WhileStmt):
        return WhileStmt(cond=_rewrite_mod_refs_expr(st.cond, mod_maps), invariants=[_rewrite_mod_refs_expr(e, mod_maps) for e in st.invariants], decreases=_rewrite_mod_refs_expr(st.decreases, mod_maps), body=_rewrite_mod_refs_block(st.body, mod_maps), line=st.line)
    if isinstance(st, UnrollStmt):
        return UnrollStmt(var=st.var, lo=_rewrite_mod_refs_expr(st.lo, mod_maps), hi=_rewrite_mod_refs_expr(st.hi, mod_maps), body=_rewrite_mod_refs_block(st.body, mod_maps), line=st.line)
    if isinstance(st, JoinStmt):
        return JoinStmt(invariants=[_rewrite_mod_refs_expr(e, mod_maps) for e in st.invariants], line=st.line)
    if isinstance(st, ReturnStmt):
        return ReturnStmt(expr=_rewrite_mod_refs_expr(st.expr, mod_maps), line=st.line)
    if isinstance(st, TargetBlockStmt):
        return TargetBlockStmt(arch=st.arch, body=_rewrite_mod_refs_block(st.body, mod_maps), line=st.line)
    if isinstance(st, Block):
        return _rewrite_mod_refs_block(st, mod_maps)
    return st


def _rewrite_mod_refs_block(blk, mod_maps):
    return Block(stmts=[_rewrite_mod_refs_stmt(s, mod_maps) for s in blk.stmts], tail_expr=_rewrite_mod_refs_expr(blk.tail_expr, mod_maps), line=blk.line)


def _rewrite_mod_refs_item(item, mod_maps):
    if isinstance(item, ConstDecl):
        item.expr = _rewrite_mod_refs_expr(item.expr, mod_maps)
    elif isinstance(item, SpecFnDecl):
        item.requires = [_rewrite_mod_refs_expr(e, mod_maps) for e in item.requires]
        item.decreases = _rewrite_mod_refs_expr(item.decreases, mod_maps)
        item.body = _rewrite_mod_refs_block(item.body, mod_maps)
    elif isinstance(item, FnDecl):
        for cl in item.contracts:
            if cl.kind in ("requires", "ensures", "decreases", "reveal", "stack"):
                cl.items = [_rewrite_mod_refs_expr(e, mod_maps) for e in cl.items]
        item.body = _rewrite_mod_refs_block(item.body, mod_maps)
    return item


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
    if isinstance(expr, CompExpr):
        sub_env = {k: v for k, v in env.items() if k != expr.var}
        return CompExpr(body=_subst_expr(expr.body, sub_env, lam_env, counter, src), var=expr.var, lo=_subst_expr(expr.lo, env, lam_env, counter, src), hi=_subst_expr(expr.hi, env, lam_env, counter, src), line=expr.line)
    if isinstance(expr, ListExpr):
        return ListExpr(elems=[_subst_expr(e, env, lam_env, counter, src) for e in expr.elems], line=expr.line)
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
        return TargetBlockStmt(arch=st.arch, body=_subst_block(st.body, env, lam_env, counter, src), needs=list(st.needs), line=st.line)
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


def _select_inline_target_block(stmts, target, fn_needs):
    """If an `inline fn` body consists of `for <arch> [needs(...)] { ... }` blocks, select the matching one."""
    if not stmts or not all(isinstance(s, TargetBlockStmt) for s in stmts):
        return stmts
    if target is None:
        return stmts
    best = None
    best_score = -1
    for s in stmts:
        if s.arch != target:
            continue
        if s.needs and not set(s.needs).issubset(fn_needs):
            continue
        score = len(s.needs)
        if score > best_score:
            best_score = score
            best = s
    if best is not None:
        return list(best.body.stmts)
    return stmts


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
        elif isinstance(st, IfStmt) and any(isinstance(node, ReturnStmt) for node in syntax_nodes(st)):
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
        elif isinstance(p.ty.base, RefType) and isinstance(a, RefExpr):
            want_m = p.ty.base.mode
            got_m = a.mode
            if want_m in ("out", "mut") and got_m == "ref":
                raise Ode2ProtoErr(
                    f"{src}: line {a.line}: cannot pass read-only `&` argument to `&{want_m}` parameter `{p.name}` of `inline fn {inl.name}`"
                )
            if want_m == "ref" and got_m == "out":
                raise Ode2ProtoErr(
                    f"{src}: line {a.line}: cannot pass write-only `&out` argument to read-only `&` parameter `{p.name}` of `inline fn {inl.name}`"
                )
            val_env[p.name] = a.expr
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
    sel_stmts = _select_inline_target_block(body.stmts, target, set(fn_needs))
    blk = _subst_block(Block(stmts=sel_stmts, tail_expr=body.tail_expr, line=body.line), val_env, lam_env, counter, src, hygienic=True)
    blk = Block(stmts=_fold_const_stmts(blk.stmts, consts), tail_expr=blk.tail_expr, line=blk.line)
    blk2 = _expand_block(blk, inlines, counter, src, depth + 1, consts=consts, target=target, fn_needs=fn_needs)
    result = _template_exit(blk2, inl.name, counter, src) or blk2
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
    for st in blk.stmts:
        hoisted = []
        if isinstance(st, LetStmt):
            e2 = _expand_expr_hoist(st.expr, inlines, counter, src, depth, hoisted, consts, target, fn_needs)
            out.extend(hoisted)
            out.append(LetStmt(name=st.name, ty=st.ty, expr=e2, storage=st.storage, line=st.line))
        elif isinstance(st, VarStmt):
            i2 = _expand_expr_hoist(st.init, inlines, counter, src, depth, hoisted, consts, target, fn_needs)
            out.extend(hoisted)
            out.append(VarStmt(name=st.name, ty=st.ty, init=i2, storage=st.storage, line=st.line))
        elif isinstance(st, AssignStmt):
            t2 = _expand_expr_hoist(st.target, inlines, counter, src, depth, hoisted, consts, target, fn_needs)
            e2 = _expand_expr_hoist(st.expr, inlines, counter, src, depth, hoisted, consts, target, fn_needs)
            out.extend(hoisted)
            out.append(AssignStmt(target=t2, expr=e2, line=st.line))
        elif isinstance(st, ExprStmt):
            e2 = _expand_expr_hoist(st.expr, inlines, counter, src, depth, out, consts, target, fn_needs, statement=True)
            if e2 is not None:
                out.append(ExprStmt(expr=e2, line=st.line))
        elif isinstance(st, ReturnStmt):
            e2 = _expand_expr_hoist(st.expr, inlines, counter, src, depth, hoisted, consts, target, fn_needs)
            out.extend(hoisted)
            out.append(ReturnStmt(expr=e2, line=st.line))
        elif isinstance(st, IfStmt):
            c2 = _expand_expr_hoist(st.cond, inlines, counter, src, depth, hoisted, consts, target, fn_needs)
            out.extend(hoisted)
            eb = _expand_block(Block(stmts=[st.else_blk], line=st.else_blk.line), inlines, counter, src, depth, consts, target, fn_needs).stmts[0] if isinstance(st.else_blk, IfStmt) else (_expand_block(st.else_blk, inlines, counter, src, depth, consts, target, fn_needs) if isinstance(st.else_blk, Block) else None)
            out.append(IfStmt(cond=c2, then_blk=_expand_block(st.then_blk, inlines, counter, src, depth, consts, target, fn_needs), else_blk=eb, line=st.line))
        elif isinstance(st, ForStmt):
            out.append(ForStmt(var=st.var, lo=st.lo, hi=st.hi, step=st.step, invariants=st.invariants, decreases=st.decreases, body=_expand_block(st.body, inlines, counter, src, depth, consts, target, fn_needs), line=st.line))
        elif isinstance(st, WhileStmt):
            out.append(WhileStmt(cond=st.cond, invariants=st.invariants, decreases=st.decreases, body=_expand_block(st.body, inlines, counter, src, depth, consts, target, fn_needs), line=st.line))
        elif isinstance(st, UnrollStmt):
            # A copy has its own lexical scope. Bind the index before
            # template calls, local sizes and type bounds are resolved.
            for body in counter.repeat(st, consts, src):
                body.stmts = _fold_const_stmts(body.stmts, consts)
                out.append(_expand_block(body, inlines, counter, src, depth, consts, target, fn_needs))
        elif isinstance(st, TargetBlockStmt):
            sub_needs = set(fn_needs) | set(st.needs)
            # Explicit arms have the same independent scopes and limits
            # as arms supplied by target-specific templates.
            scope = counter if depth else _Expansion()
            body = _expand_block(st.body, inlines, scope, src, depth, consts, st.arch, sub_needs)
            out.append(replace(st, body=body))
        elif isinstance(st, Block):
            out.append(_expand_block(st, inlines, counter, src, depth, consts, target, fn_needs))
        else:
            out.append(st)
    tail2 = _expand_expr_hoist(blk.tail_expr, inlines, counter, src, depth, out, consts, target, fn_needs)
    return Block(stmts=out, tail_expr=tail2, line=blk.line)


def _inline_has_target_blocks(inlines):
    for inl in inlines.values():
        if any(isinstance(s, TargetBlockStmt) for s in inl.body.stmts):
            return True
    return False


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

    has_tgt_inlines = _inline_has_target_blocks(inlines)
    for it in items_no_inlines:
        if isinstance(it, FnDecl):
            fn_needs = _fn_needs(it)
            fn_src = getattr(it, '_src', src)
            has_explicit_tb = any(isinstance(s, (TargetBlockStmt, AsmBlockStmt)) for s in it.body.stmts)
            if has_tgt_inlines and not has_explicit_tb and target is None:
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
