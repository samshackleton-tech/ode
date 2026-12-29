#!/usr/bin/env python3
"""Compile-time staging pass (`inline fn` templates, lambdas, `unroll`, and constant evaluation).

Everything in this pass resolves deterministically at compile time into flat AST nodes
(zero vtables, zero indirect jumps, zero verifier changes):
  1. `inline fn` expansion including `comptime` arguments and higher-order `inline fn(...)`
     lambdas, forbidding `return` inside runtime loops inside `inline fn`.
  2. Compile-time constant integer evaluation (`const` declarations, `1 << 51`, etc.).
"""
import copy
from collections.abc import Set
from dataclasses import dataclass, is_dataclass, replace
from ode2_parse import (
    FileAst, ConstDecl, TypeDecl, StructDecl, SpecFnDecl, InlineFnDecl, FnDecl, syntax_nodes, ArrayType, SliceType,
    RefType, NamedType, FnType, Block, LetStmt, VarStmt, AssignStmt, ExprStmt, IfStmt, MatchStmt, ForStmt, WhileStmt,
    UnrollStmt, ReturnStmt, TargetBlockStmt, IntLit, BoolLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr,
    FieldExpr, StructLitExpr, RefExpr, LambdaExpr, rebuilt, renamed,
)


class Ode2ProtoErr(Exception):
    """Compile-time staging error in `inline fn` or `unroll` expansion."""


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


def _fn_needs(item):
    out = set()
    for cl in getattr(item, "contracts", ()):
        if cl.kind == "needs":
            out.update(cl.items)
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
        """An expression, a type, a statement or a block, and what is in it."""
        if isinstance(e, IdentExpr):
            name = self.resolve(e.name, e.line, self.values)
            return e if name == e.name else replace(e, name=name)
        if isinstance(e, FieldExpr) and isinstance(e.base, IdentExpr) and e.base.name not in self.values:
            exports = self.aliases.get(e.base.name, {})
            if e.field in exports:
                return IdentExpr(name=exports[e.field], line=e.line)
        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
            # In f(f) only a function parameter can bind the first f.
            name = self.resolve(e.callee.name, e.callee.line, self.callbacks)
            return replace(e, callee=replace(e.callee, name=name), args=[self.expr(a) for a in e.args])
        if isinstance(e, (LambdaExpr, FnType)):
            return self.function(e)
        if isinstance(e, (StructLitExpr, NamedType)):
            e = replace(e, name=self.resolve(e.name, e.line))
        return rebuilt(e, lambda x, scope: scope.expr(x), self, lambda scope, name, _: scope.bind(name)) if is_dataclass(e) else e

    def function(self, fn):
        scope = replace(self, values=self.values.union(p.name for p in fn.params),
                        callbacks=self.callbacks.union(p.name for p in fn.params if isinstance(p.ty.base, FnType)))
        for p in fn.params:
            p.ty = scope.expr(p.ty)
        if isinstance(fn, SpecFnDecl):
            fn.ret_ty = scope.expr(fn.ret_ty)
            fn.decreases = scope.expr(fn.decreases)
        else:
            if fn.ret is not None:
                fn.ret = scope.expr(fn.ret)
            post = scope.bind('result') if fn.ret else scope
            for cl in fn.contracts:
                if cl.kind in ('requires', 'ensures', 'reveal', 'decreases', 'stack'):
                    at = post if cl.kind == 'ensures' else scope
                    cl.items = [at.expr(e) for e in cl.items]
        if not isinstance(fn, FnType) and fn.body is not None:
            fn.body = scope.expr(fn.body)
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
        scope.function(it)
    return it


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
            yield renamed(st.body, env, {})


def _fresh_block(blk, env, counter, called=None):
    """A copy of this block, in which each `let` and `var` has a new name, and `env` and `called` say what stands for its other names."""
    env, stmts = dict(env), []
    for st in blk.stmts:
        new = renamed(st, env, called or {})
        # Both the type and the initializer see the preceding bindings.
        if isinstance(st, (LetStmt, VarStmt)):
            new.name = counter.fresh(st.name)
            env[st.name] = new.name
        stmts.append(new)
    return Block(stmts=stmts, tail_expr=renamed(blk.tail_expr, env, called or {}), line=blk.line)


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
                lifted = _fresh_block(prefix, {}, counter)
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
    fn_env = {}
    sub_inlines = dict(inlines)
    preamble = []
    for p, a in zip(inl.params, args):
        if isinstance(a, LambdaExpr):
            lam_nm = counter.fresh(p.name, '__lam')
            sub_inlines[lam_nm] = InlineFnDecl(
                name=lam_nm, params=a.params, ret=a.ret, contracts=a.contracts, body=a.body, line=a.line
            )
            fn_env[p.name] = IdentExpr(name=lam_nm, line=a.line)
        elif isinstance(p.ty.base, FnType) and isinstance(a, IdentExpr):
            # The argument names a function. Preserve the target through
            # staging; a named template expands at the call like any other.
            fn_env[p.name] = a
        elif isinstance(p.ty.base, RefType):
            want_m = p.ty.base.mode
            if isinstance(a, RefExpr):
                got_m = a.mode
                if want_m in ("out", "mut") and got_m != want_m:
                    raise Ode2ProtoErr(
                        f"{src}: line {a.line}: cannot pass `{got_m}` argument to `{want_m}` parameter `{p.name}` of `inline fn {inl.name}`"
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
        arg.ty = renamed(arg.ty, val_env, {})
    body = inl.body
    if getattr(inl, '_src', src) != src:
        # An imported template expands into the caller's instruction map.
        # Its own line numbers would identify unrelated lines in the caller.
        body = copy.deepcopy(body)
        for node in syntax_nodes(body):
            if hasattr(node, 'line'):
                node.line = line
    chosen = _template_body(body, inl.name, target, fn_needs, src)
    blk = _fresh_block(chosen, val_env, counter, fn_env)
    blk = Block(stmts=_fold_const_stmts(blk.stmts, consts), tail_expr=blk.tail_expr, line=blk.line)
    blk2 = _expand_block(blk, sub_inlines, counter, src, depth + 1, consts=consts, target=target, fn_needs=fn_needs)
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


def stage_file(file_ast, target):
    """Expand all `inline fn` calls (including higher-order lambdas, `comptime`, and target blocks)
    for `target` (`"x86_64"` or `"arm64"`). Returns a flat `FileAst` ready for typechecking (`ode2_type.py`)."""
    if target not in ("x86_64", "arm64"):
        raise Ode2ProtoErr(f"{file_ast.src}: expected explicit target (`x86_64` or `arm64`), got {target!r}")
    src = file_ast.src

    consts = {}
    inlines = {}
    items_no_inlines = []
    for it in file_ast.items:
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

    def _filter_contracts(clauses):
        out = []
        for cl in clauses:
            if cl.target is not None:
                if cl.target != target:
                    continue
                out.append(replace(cl, target=None))
            else:
                out.append(cl)
        return out

    for it in items_no_inlines:
        if isinstance(it, FnDecl):
            it.contracts = _filter_contracts(it.contracts)
            fn_needs = _fn_needs(it)
            fn_src = getattr(it, '_src', src)
            it.body = _expand_block(it.body, inlines, _Expansion(), fn_src,
                                    consts=consts, target=target, fn_needs=fn_needs)
        elif isinstance(it, StructDecl):
            for m in it.methods:
                if isinstance(m, FnDecl):
                    m.contracts = _filter_contracts(m.contracts)
                    m.body = _expand_block(m.body, inlines, _Expansion(), src,
                                           consts=consts, target=target, fn_needs=_fn_needs(m))

    return FileAst(uses=list(file_ast.uses), items=items_no_inlines, src=src)
