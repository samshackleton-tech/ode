#!/usr/bin/env python3
"""High-Level Ode Phase 4: Liveness, Interference, Deterministic Reg/Stack Allocation & Calling Conv."""
import re
from hl_ast import (
    HLErr, Num, Var, IndexLoad, BinOp, Cmp, BoolOp, NotOp, Select, Call,
    LetStmt, BufStmt, AssignStmt, StoreStmt, IfStmt, WhileStmt, ForStmt, StackDeclStmt,
    ReturnStmt, BreakStmt, ContinueStmt, JoinStmt, CheckStmt, ExprStmt, BlockStmt,
    X86_ARGS, X86_PRIVATE_ARGS, X86_SCRATCH, X86_CALLER_POOL, X86_CALLEE_SAVED, X86_REG32, X86_REG8,
    ARM_ARGS, ARM_PRIVATE_ARGS, ARM_SCRATCH, ARM_CALLER_POOL, ARM_CALLEE_SAVED,
    _VEC4_INTRINSICS, _VEC16_INTRINSICS, _calls_a_fn,
    _is_on_stack, _used_vars_expr, _has_real_call_expr, _collect_real_calls_expr,
    _expr_is_tail_call, _stmts_always_exit, _clobber_sensitive_vars, iter_real_asm,
)


def _spec_vars(s, allowed):
    if not s:
        return set()
    return {tok for tok in re.findall(r"\b[A-Za-z_]\w*(?:\$\d+)?\b", s) if tok in allowed}


def _loop_clause_vars(st, allowed):
    cv = set()
    for m in st.maintains:
        cv |= _spec_vars(m, allowed)
    for _, _, is_, rs_ in st.writes:
        cv |= _spec_vars(is_, allowed) | _spec_vars(rs_, allowed)
    cv |= _spec_vars(st.decreases, allowed)
    return cv


def _backward_liveness(
    stmts,
    *,
    spec_tracked,
    tracked_set=None,
    vec_vars=frozenset(),
    fn_names=None,
    self_name=None,
    on_def=None,
    on_calls=None,
    vector_inputs=None,
):
    """Single shared reverse-CFG fixed-point liveness engine for both call-crossing analysis
    (`on_calls` callback) and register-interference graph construction (`on_def` callback)."""
    def filt(vs):
        return (vs & tracked_set) if tracked_set is not None else vs

    def walk_back(body, live_out, brk_live=frozenset(), cont_live=frozenset()):
        live = set(live_out)
        for st in reversed(body):
            if isinstance(st, ReturnStmt):
                if st.expr is None:
                    live = set()
                else:
                    if on_calls is not None and not _expr_is_tail_call(st.expr, fn_names, self_name):
                        cs = _collect_real_calls_expr(st.expr, fn_names)
                        if cs and not isinstance(st.expr, Call):
                            on_calls(_used_vars_expr(st.expr), cs)
                    live = filt(_used_vars_expr(st.expr))
            elif isinstance(st, BreakStmt):
                live = set(brk_live)
            elif isinstance(st, ContinueStmt):
                live = set(cont_live)
            elif isinstance(st, BufStmt):
                if on_def is not None:
                    on_def(st.name, live)
                    live = live - {st.name}
            elif isinstance(st, JoinStmt):
                for f in st.facts:
                    live |= _spec_vars(f, spec_tracked)
                for _, _, is_, rs_ in st.writes or getattr(st, "_carried_writes", ()):
                    live |= _spec_vars(is_, spec_tracked) | _spec_vars(rs_, spec_tracked)
                for f in getattr(st, "_carried_facts", ()):
                    live |= _spec_vars(f, spec_tracked)
            elif isinstance(st, CheckStmt):
                for f in st.facts:
                    live |= _spec_vars(f, spec_tracked)
            elif isinstance(st, LetStmt):
                rhs_v = filt(_used_vars_expr(st.expr)) if st.expr is not None else set()
                if on_def is not None:
                    clob_v = filt(_clobber_sensitive_vars(st.expr, is_vec=(st.name in vec_vars))) if st.expr is not None else set()
                    on_def(st.name, live | clob_v)
                after = live - {st.name}
                if on_calls is not None and st.expr is not None:
                    cs = _collect_real_calls_expr(st.expr, fn_names)
                    if cs:
                        extra = _used_vars_expr(st.expr) if not isinstance(st.expr, Call) else set()
                        on_calls(after | extra, cs)
                live = after | rhs_v
            elif isinstance(st, AssignStmt):
                rhs_v = filt(_used_vars_expr(st.expr))
                if st.op == ":=":
                    if on_def is not None:
                        on_def(st.target, live | filt(_clobber_sensitive_vars(st.expr, is_vec=(st.target in vec_vars))))
                    after = live - {st.target}
                else:
                    if on_def is not None:
                        on_def(st.target, live | rhs_v)
                    after = live | filt({st.target})
                if on_calls is not None:
                    cs = _collect_real_calls_expr(st.expr, fn_names)
                    if cs:
                        extra = _used_vars_expr(st.expr) if not isinstance(st.expr, Call) else set()
                        on_calls(after | extra, cs)
                live = after | rhs_v
            elif isinstance(st, StoreStmt):
                raw_u = {st.buf} | _used_vars_expr(st.idx) | _used_vars_expr(st.expr)
                if on_calls is not None:
                    cs = _collect_real_calls_expr(st.idx, fn_names) + _collect_real_calls_expr(st.expr, fn_names)
                    if cs:
                        on_calls(live | raw_u, cs)
                live = live | filt(raw_u)
            elif isinstance(st, ExprStmt):
                if on_calls is not None:
                    cs = _collect_real_calls_expr(st.expr, fn_names)
                    if cs:
                        extra = _used_vars_expr(st.expr) if not isinstance(st.expr, Call) else set()
                        on_calls(live | extra, cs)
                live = live | filt(_used_vars_expr(st.expr))
            elif isinstance(st, IfStmt):
                lt = walk_back(st.then_body, live, brk_live, cont_live)
                le = walk_back(st.else_body, live, brk_live, cont_live) if st.else_body else set(live)
                if on_calls is not None:
                    cs = _collect_real_calls_expr(st.cond, fn_names)
                    if cs:
                        on_calls(lt | le | _used_vars_expr(st.cond), cs)
                live = lt | le | filt(_used_vars_expr(st.cond))
            elif isinstance(st, WhileStmt):
                cv = _loop_clause_vars(st, spec_tracked)
                cond_v = filt(_used_vars_expr(st.cond))
                head_in = set(live) | cv | cond_v
                while True:
                    prev = set(head_in)
                    b_in = walk_back(st.body, head_in, brk_live=live, cont_live=head_in)
                    if on_calls is not None:
                        cs = _collect_real_calls_expr(st.cond, fn_names)
                        if cs:
                            on_calls(b_in | head_in | _used_vars_expr(st.cond), cs)
                    head_in = head_in | b_in | cv | cond_v
                    if head_in == prev:
                        break
                walk_back(st.body, head_in, brk_live=live, cont_live=head_in)
                live = head_in
            elif isinstance(st, ForStmt):
                cv = _loop_clause_vars(st, spec_tracked)
                hi_v = filt(_used_vars_expr(st.hi))
                var_v = filt({st.var})
                head_in = set(live) | cv | hi_v | var_v
                while True:
                    prev = set(head_in)
                    step_in = head_in | var_v
                    if on_def is not None:
                        on_def(st.var, head_in)
                    b_in = walk_back(st.body, step_in, brk_live=live, cont_live=step_in)
                    head_in = head_in | b_in | cv | hi_v | var_v
                    if head_in == prev:
                        break
                step_in = head_in | var_v
                if on_def is not None:
                    on_def(st.var, head_in)
                walk_back(st.body, step_in, brk_live=live, cont_live=step_in)
                after_lo = head_in - {st.var}
                if on_calls is not None:
                    cs = _collect_real_calls_expr(st.lo, fn_names) + _collect_real_calls_expr(st.hi, fn_names)
                    if cs:
                        on_calls(after_lo | _used_vars_expr(st.lo) | _used_vars_expr(st.hi), cs)
                live = after_lo | filt(_used_vars_expr(st.lo)) | hi_v
            if vector_inputs is not None:
                # Loop revisits replace earlier approximations. Keep both
                # live inputs and the destination of this statement.
                busy = live & vec_vars
                dest = st.name if isinstance(st, LetStmt) else st.target if isinstance(st, AssignStmt) else None
                if dest in vec_vars:
                    busy.add(dest)
                vector_inputs[id(st)] = busy
        return live

    walk_back(stmts, set())


def _analyze_calls_and_vars(stmts, param_names, fn_names, self_name=None, arch=None, written_vars=None, src=""):
    """Collect declared locals, inferred types, explicit stack vars, buffers, and exact per-variable crossed non-tail calls."""
    locals_order = []   # [(name, ty, mutable, line)]
    local_types = {}
    stack_vars = set()  # names declared with explicit `stack var` / `stack let` / `stack for` / `stack(...) a, b`
    stack_decls = []    # [(names, on_stack, line)]
    bufs = []           # [(name, size, align, line)]
    has_non_tail_call = [False]
    live_across_call = set()
    var_crossed_calls = {}  # var_name -> list[Call]

    def record_crossed(vset, calls):
        if not calls:
            return
        live_across_call.update(vset)
        for v in vset:
            lst = var_crossed_calls.setdefault(v, [])
            for c in calls:
                if c not in lst:
                    lst.append(c)

    def infer_ty(e):
        if isinstance(e, IndexLoad):
            if e.width in ("u32x4", "u32x16"):
                return e.width
            return "u8" if e.width == "u8" else "u64"
        if isinstance(e, Var):
            return local_types.get(e.name, "u64")
        if isinstance(e, Call):
            if _calls_a_fn(e.name, fn_names):
                return "u64"
            if e.name in _VEC4_INTRINSICS:
                return "u32x4"
            if e.name in _VEC16_INTRINSICS:
                return "u32x16"
            if e.name in ("vprord", "shl32", "shr32", "unpacklo32", "unpackhi32", "unpacklo64", "unpackhi64") and e.args:
                return infer_ty(e.args[0])
            return "u64"
        if isinstance(e, BinOp):
            lt = infer_ty(e.left)
            if lt in ("u32x4", "u32x16"):
                return lt
            rt = infer_ty(e.right)
            if rt in ("u32x4", "u32x16"):
                return rt
            return "u64"
        return "u64"

    def walk(body):
        for st in body:
            if isinstance(st, LetStmt):
                ty = st.ty or (infer_ty(st.expr) if st.expr is not None else "u64")
                if st.name not in local_types:
                    local_types[st.name] = ty
                    locals_order.append((st.name, ty, st.mutable, st.line))
                if _is_on_stack(st.on_stack, arch):
                    stack_vars.add(st.name)
                if st.expr is not None and _has_real_call_expr(st.expr, fn_names):
                    has_non_tail_call[0] = True
            elif isinstance(st, BufStmt):
                bufs.append((st.name, st.size, st.align, st.line))
                local_types[st.name] = "buf"
            elif isinstance(st, AssignStmt):
                if _has_real_call_expr(st.expr, fn_names):
                    has_non_tail_call[0] = True
            elif isinstance(st, StoreStmt):
                if _has_real_call_expr(st.idx, fn_names) or _has_real_call_expr(st.expr, fn_names):
                    has_non_tail_call[0] = True
            elif isinstance(st, IfStmt):
                if _has_real_call_expr(st.cond, fn_names):
                    has_non_tail_call[0] = True
                walk(st.then_body)
                walk(st.else_body)
            elif isinstance(st, WhileStmt):
                if _has_real_call_expr(st.cond, fn_names):
                    has_non_tail_call[0] = True
                walk(st.body)
            elif isinstance(st, ForStmt):
                if st.var not in local_types:
                    local_types[st.var] = "u64"
                    locals_order.append((st.var, "u64", True, st.line))
                if _is_on_stack(st.on_stack, arch):
                    stack_vars.add(st.var)
                if _has_real_call_expr(st.lo, fn_names) or _has_real_call_expr(st.hi, fn_names):
                    has_non_tail_call[0] = True
                walk(st.body)
            elif isinstance(st, StackDeclStmt):
                stack_decls.append((st.names, st.on_stack, st.line))
            elif isinstance(st, ReturnStmt):
                if st.expr is not None and _has_real_call_expr(st.expr, fn_names):
                    if not _expr_is_tail_call(st.expr, fn_names, self_name):
                        has_non_tail_call[0] = True
            elif isinstance(st, ExprStmt):
                if _has_real_call_expr(st.expr, fn_names):
                    has_non_tail_call[0] = True

    walk(stmts)
    param_set = set(param_names)
    decl_stack_params = set()
    for names, on_stack, line in stack_decls:
        applies = _is_on_stack(on_stack, arch)
        for nm in names:
            if nm in param_set:
                if applies:
                    decl_stack_params.add(nm)
                continue
            matches = [k for k in local_types if k == nm or k.startswith(nm + "$")]
            if not matches:
                loc_pfx = f"{src}: line {line}: " if src else f"line {line}: "
                raise HLErr(
                    f"{loc_pfx}unknown variable `{nm}` in `stack` declaration "
                    f"(must name a parameter, local `let`/`var`, or `for` counter of this function; "
                    f"to declare a stack local directly, write `stack var {nm}: u64 := ...`)"
                )
            if any(local_types[k] == "buf" for k in matches):
                loc_pfx = f"{src}: line {line}: " if src else f"line {line}: "
                raise HLErr(
                    f"{loc_pfx}cannot list buffer `{nm}` in `stack` declaration "
                    f"(`buf` arrays already live on the stack)"
                )
            if applies:
                stack_vars.update(matches)
    if has_non_tail_call[0]:
        wvars = set(written_vars) if written_vars is not None else set()
        # Local scalar/vector variables and mutated parameters are emitted by their machine register
        # in `place` clauses; read-only contract parameters stay bound to entry symbols in Core.lean.
        reg_tracked = {nm for nm, ty in local_types.items() if ty != "buf"} | (param_set & wvars)
        _backward_liveness(
            stmts,
            spec_tracked=reg_tracked,
            fn_names=fn_names,
            self_name=self_name,
            on_calls=record_crossed,
        )
    return locals_order, local_types, stack_vars, bufs, has_non_tail_call[0], live_across_call, var_crossed_calls, decl_stack_params


def compute_interference(self):
    """Compute exact AST backward liveness and interference graph `interf[v]` for all locals and parameters.
    Two variables interfere iff one is live at a point where the other is defined/written,
    so disjoint `if/else` or early-return branches AND dead parameters freely release their registers!"""
    interf = {nm: set() for nm, _, _, _ in self.locals_order}
    for pn in self.param_names:
        interf.setdefault(pn, set())
    for b in self.bufs:
        interf.setdefault(b[0], set())
    tracked_set = set(interf.keys())
    vec_vars = {nm for nm, ty, _, _ in self.locals_order if ty in ("u32x4", "u32x16")}
    spec_tracked = {
        tok for tok in tracked_set
        if not (tok in self.param_set and tok not in self.fn_written_vars)
    }

    def add_interf(v, live_set):
        if v not in tracked_set:
            return
        for u in live_set:
            if u in tracked_set and u != v:
                interf[v].add(u)
                interf[u].add(v)

    self.vector_inputs = {}
    _backward_liveness(
        self.stmts,
        spec_tracked=spec_tracked,
        tracked_set=tracked_set,
        vec_vars=vec_vars,
        on_def=add_interf,
        vector_inputs=self.vector_inputs if self.arch == 'x86_64' and vec_vars else None,
    )
    return interf


def _for_counters(body, out):
    """The names that count a `for` (there is no declaration of one to write `stack` before). (`body`: the
    statements as the allocator has them, with the blocks of their own already taken into what holds them.)"""
    for st in body:
        if isinstance(st, ForStmt):
            out.add(st.var)
            _for_counters(st.body, out)
        elif isinstance(st, IfStmt):
            _for_counters(st.then_body, out)
            _for_counters(st.else_body, out)
        elif isinstance(st, WhileStmt):
            _for_counters(st.body, out)
    return out


def _use_weights(body, depth=0, out=None):
    """How much each variable is used: one for each statement that reads or writes it, and eight times as
    much for each loop the statement is in. (What is used least costs least to keep in memory.)"""
    out = {} if out is None else out

    def add(names, d):
        for v in names:
            out[v] = out.get(v, 0) + 8 ** d

    for st in body:
        if isinstance(st, LetStmt):
            add({st.name} | (_used_vars_expr(st.expr) if st.expr is not None else set()), depth)
        elif isinstance(st, AssignStmt):
            add({st.target} | _used_vars_expr(st.expr), depth)
        elif isinstance(st, StoreStmt):
            add({st.buf} | _used_vars_expr(st.idx) | _used_vars_expr(st.expr), depth)
        elif isinstance(st, (ExprStmt, ReturnStmt)):
            if st.expr is not None:
                add(_used_vars_expr(st.expr), depth)
        elif isinstance(st, IfStmt):
            add(_used_vars_expr(st.cond), depth)
            _use_weights(st.then_body, depth, out)
            _use_weights(st.else_body, depth, out)
        elif isinstance(st, WhileStmt):
            add(_used_vars_expr(st.cond), depth + 1)
            _use_weights(st.body, depth + 1, out)
        elif isinstance(st, ForStmt):
            add(_used_vars_expr(st.lo), depth)
            add({st.var} | _used_vars_expr(st.hi), depth + 1)
            _use_weights(st.body, depth + 1, out)
    return out


def allocate_vars(self):
    c_abi_regs = ARM_ARGS if self.arch == "arm64" else X86_ARGS
    priv_regs = ARM_PRIVATE_ARGS if self.arch == "arm64" else X86_PRIVATE_ARGS
    if self.allow_private_args and len(self.params) > len(c_abi_regs):
        arg_regs = priv_regs
    else:
        arg_regs = c_abi_regs
    if len(self.params) > len(arg_regs):
        convention = 'private' if self.allow_private_args else 'C-ABI'
        slots = ', '.join(p for p, _ in self.params)
        raise HLErr(
            f"{self.src}: line {self.fn_line}: fn `{self.fn_name}` has {len(self.params)} ABI register arguments "
            f"(max {len(arg_regs)} in {convention} registers; each `[]T` slice expands to `ptr` + `len`): {slots}"
        )
    self.fn_arg_regs = list(arg_regs[:len(self.params)])

    interf = compute_interference(self)
    self._interf = interf
    default_clob = (set(ARM_ARGS + ARM_SCRATCH + ARM_CALLER_POOL) if self.arch == "arm64"
                    else set(X86_ARGS + X86_SCRATCH + X86_CALLER_POOL))
    ret_reg = "x0" if self.arch == "arm64" else "rax"

    stack_params = set(getattr(self, "stack_params", ()))
    self.stack_param_spills = []  # [(pname, entry_reg)]

    # Gather all call nodes once (used for private self-recursive pass-through detection,
    # self-call clobber sets, and extra marshal saves).
    all_call_nodes = []
    self_call_in_loop = [False]
    def _gather_calls(body, in_loop=False):
        def _add(cs):
            all_call_nodes.extend(cs)
            if in_loop and any(c.name == self.fn_name for c in cs):
                self_call_in_loop[0] = True
        for st in body:
            if isinstance(st, LetStmt) and st.expr is not None:
                _add(_collect_real_calls_expr(st.expr, self.fn_names))
            elif isinstance(st, AssignStmt):
                _add(_collect_real_calls_expr(st.expr, self.fn_names))
            elif isinstance(st, StoreStmt):
                _add(_collect_real_calls_expr(st.idx, self.fn_names))
                _add(_collect_real_calls_expr(st.expr, self.fn_names))
            elif isinstance(st, ExprStmt):
                _add(_collect_real_calls_expr(st.expr, self.fn_names))
            elif isinstance(st, ReturnStmt) and st.expr is not None:
                _add(_collect_real_calls_expr(st.expr, self.fn_names))
            elif isinstance(st, IfStmt):
                _add(_collect_real_calls_expr(st.cond, self.fn_names))
                _gather_calls(st.then_body, in_loop)
                _gather_calls(st.else_body, in_loop)
            elif isinstance(st, WhileStmt):
                _add(_collect_real_calls_expr(st.cond, self.fn_names))
                _gather_calls(st.body, True)
            elif isinstance(st, ForStmt):
                _add(_collect_real_calls_expr(st.lo, self.fn_names))
                _add(_collect_real_calls_expr(st.hi, self.fn_names))
                _gather_calls(st.body, True)
            elif isinstance(st, BlockStmt):
                _gather_calls(st.body, in_loop)
    _gather_calls(self.stmts)

    # Registers clobbered by non-self callees (body clobbers or argument marshaling).
    self_non_self_clob = set()
    for _c in all_call_nodes:
        if _c.name != self.fn_name:
            self_non_self_clob |= self.callee_clobbers.get(_c.name, default_clob)
            _c_regs = self.callee_arg_regs.get(_c.name, c_abi_regs)
            for _k in range(min(len(_c.args), len(_c_regs))):
                self_non_self_clob.add(_c_regs[_k])

    # For private helpers taking more parameters than C-ABI registers (>6 on x86_64, >8 on arm64)
    # that also make calls, place call-live parameters (buffer & proof-clause params first) into
    # call-safe registers within `priv_regs[:len(self.params)]` without disturbing parameters
    # that are already pass-through safe in their default registers!
    if self.allow_private_args and len(self.params) > len(c_abi_regs):
        call_live_idxs = [
            i for i, (pn, _) in enumerate(self.params)
            if self.var_crossed_calls.get(pn) and pn not in stack_params
        ]
        if call_live_idxs:
            # Permute ONLY within `priv_regs[:len(self.params)]` so the helper never claims extra
            # callee-saved arg registers beyond `len(self.params) - len(c_abi_regs)` (which callers must marshal).
            allowed_regs = list(priv_regs[:len(self.params)])
            all_cs = set(ARM_CALLEE_SAVED if self.arch == "arm64" else X86_CALLEE_SAVED)
            chosen = list(allowed_regs)

            def _reg_safe_for_param(idx, reg):
                pn = self.params[idx][0]
                for c in self.var_crossed_calls.get(pn, ()):
                    if c.name == self.fn_name:
                        # This choice moves the recursive destination too.
                        # Argument idx must pass through in its own slot and survive every
                        # non-self call in the body (otherwise the recursive call clobbers it).
                        if (idx >= len(c.args) or not isinstance(c.args[idx], Var) or c.args[idx].name != pn
                                or pn in self.fn_written_vars or self_call_in_loop[0] or reg == ret_reg):
                            return False
                        for c2 in all_call_nodes:
                            if c2.name == self.fn_name:
                                continue
                            if reg in self.callee_clobbers.get(c2.name, default_clob):
                                return False
                            c2_regs = self.callee_arg_regs.get(c2.name, c_abi_regs)
                            for k2 in range(min(len(c2.args), len(c2_regs))):
                                if c2_regs[k2] == reg:
                                    ae2 = c2.args[k2]
                                    if not (isinstance(ae2, Var) and ae2.name == pn):
                                        return False
                        continue
                    if reg in self.callee_clobbers.get(c.name, default_clob):
                        return False
                    c_regs = self.callee_arg_regs.get(c.name, c_abi_regs)
                    for k in range(min(len(c.args), len(c_regs))):
                        if c_regs[k] == reg:
                            ae = c.args[k]
                            if not (isinstance(ae, Var) and ae.name == pn):
                                return False
                return True

            p_proof = set(getattr(self, "proof_clause_vars", ()))

            def _prio(i):
                pn, pty = self.params[i]
                is_buf = (
                    pty == "bytes"
                    or (isinstance(pty, str) and (pty.endswith("bytes") or bool(re.fullmatch(r"\d+\s+u32", pty.strip()))))
                )
                return (0 if is_buf else (1 if pn in p_proof else 2), i)

            unsafe_live = [i for i in sorted(call_live_idxs, key=_prio) if not _reg_safe_for_param(i, chosen[i])]
            live_set = set(call_live_idxs)
            donor_idxs = [j for j in range(len(self.params)) if j not in live_set]
            for i in unsafe_live:
                cand = [j for j in donor_idxs if _reg_safe_for_param(i, chosen[j])]
                # Prefer call-safe caller-saved slots first (preserving callee-saved regs for locals).
                cand.sort(key=lambda j: (1 if chosen[j] in all_cs else 0, j))
                if cand:
                    j = cand[0]
                    chosen[i], chosen[j] = chosen[j], chosen[i]
                    donor_idxs.remove(j)
            self.fn_arg_regs = chosen
            arg_regs = chosen
    # The outer caller receives this list after lowering. A recursive
    # caller needs the same convention now, even if no slots moved.
    if self.self_call_line is not None:
        self.callee_arg_regs[self.fn_name] = self.fn_arg_regs

    def _is_self_passthrough_safe(pname, idx):
        """True iff private recursive fn `self.fn_name` can keep immutable `pname` in-place in `arg_regs[idx]`
        and advertise `arg_regs[idx]` in `calling { preserves ... }` by induction across self-calls."""
        areg = arg_regs[idx]
        if (not self.allow_private_args) or self_call_in_loop[0] or areg == ret_reg or pname in self.fn_written_vars:
            return False
        for c in all_call_nodes:
            if c.name != self.fn_name:
                if areg in self.callee_clobbers.get(c.name, default_clob):
                    return False
            c_regs = self.callee_arg_regs.get(c.name, c_abi_regs)
            for k in range(min(len(c.args), len(c_regs))):
                if c_regs[k] == areg:
                    ae = c.args[k]
                    if not (isinstance(ae, Var) and ae.name == pname):
                        return False
        return True

    self_passthrough_regs = set()
    self.self_passthrough_regs = self_passthrough_regs

    def _call_clob_for_param(pname, idx):
        """True iff parameter `pname` in `arg_regs[idx]` is clobbered by any non-tail call it crosses."""
        areg = arg_regs[idx]
        crossed = self.var_crossed_calls.get(pname, ())
        if not crossed:
            return False
        self_safe = _is_self_passthrough_safe(pname, idx)
        for c in crossed:
            if c.name == self.fn_name:
                if self_safe:
                    continue
                return True
            c_clob = self.callee_clobbers.get(c.name, default_clob)
            if areg in c_clob:
                return True
            c_regs = self.callee_arg_regs.get(c.name, c_abi_regs)
            # Overwritten by call argument marshaling whenever `areg` is a target arg reg of `c`
            # unless `c` passes `Var(pname)` directly into that exact register.
            for k in range(min(len(c.args), len(c_regs))):
                if c_regs[k] == areg:
                    ae = c.args[k]
                    if not (isinstance(ae, Var) and ae.name == pname):
                        return True
        if self_safe and any(c.name == self.fn_name for c in crossed):
            self_passthrough_regs.add(areg)
        return False

    used_regs = set()
    all_callee_saved = list(ARM_CALLEE_SAVED if self.arch == "arm64" else X86_CALLEE_SAVED)
    callee_pool_all = [r for r in all_callee_saved if r not in self.fn_arg_regs]

    def _x86_expr_need(e):
        if e is None or isinstance(e, (Num, Var)):
            return 0
        if isinstance(e, IndexLoad):
            base_extra = 1 if (isinstance(e.buf, str) and e.buf in stack_params) else 0
            idx_need = _x86_expr_need(e.idx)
            if base_extra and not isinstance(e.idx, (Num, Var)):
                return max(2, 1 + idx_need + base_extra)
            return 1 + idx_need + base_extra
        if isinstance(e, BinOp):
            if isinstance(e.right, Num):
                return _x86_expr_need(e.left)
            if isinstance(e.right, Var):
                return max(_x86_expr_need(e.left), 1)
            return max(_x86_expr_need(e.left), _x86_expr_need(e.right) + 1)
        if isinstance(e, Select):
            return max(_x86_expr_need(e.cond), _x86_expr_need(e.then_e), _x86_expr_need(e.else_e)) + 1
        if isinstance(e, Cmp):
            return max(_x86_expr_need(e.left), _x86_expr_need(e.right) + (0 if isinstance(e.right, Num) else 1))
        if isinstance(e, BoolOp):
            return max(_x86_expr_need(e.left), _x86_expr_need(e.right))
        if isinstance(e, NotOp):
            return _x86_expr_need(e.expr)
        if isinstance(e, Call):
            return max((_x86_expr_need(a) for a in e.args), default=0) + (1 if len(e.args) >= 2 else 0)
        return 0

    def _x86_stmts_max_need(body):
        mx = 0
        for st in body:
            if isinstance(st, (LetStmt, AssignStmt)):
                mx = max(mx, _x86_expr_need(st.expr))
            elif isinstance(st, ReturnStmt):
                if st.expr is not None and not isinstance(st.expr, (Num, Var)):
                    mx = max(mx, 1 + _x86_expr_need(st.expr))
            elif isinstance(st, StoreStmt):
                if isinstance(st.buf, str) and st.buf in stack_params:
                    mx = max(mx, 3)
                else:
                    mx = max(mx, 1 + _x86_expr_need(st.idx) + _x86_expr_need(st.expr))
            elif isinstance(st, ExprStmt):
                mx = max(mx, _x86_expr_need(st.expr))
            elif isinstance(st, IfStmt):
                mx = max(mx, _x86_expr_need(st.cond), _x86_stmts_max_need(st.then_body), _x86_stmts_max_need(st.else_body))
            elif isinstance(st, WhileStmt):
                mx = max(mx, _x86_expr_need(st.cond), _x86_stmts_max_need(st.body))
            elif isinstance(st, ForStmt):
                mx = max(mx, _x86_expr_need(st.lo), _x86_expr_need(st.hi), _x86_stmts_max_need(st.body))
            elif isinstance(st, BlockStmt):
                mx = max(mx, _x86_stmts_max_need(st.body))
        return mx

    def _x86_stmts_need3(body):
        return _x86_stmts_max_need(body) >= 3

    # Scratch registers join the variable pool only when no expression can need them:
    # need >= 3 keeps all of {r10, r11, rax}; need == 2 frees r11; need <= 1 frees r11 and r10.
    x86_max_need = _x86_stmts_max_need(self.stmts) if self.arch == "x86_64" else 99
    x86_scratch_extra = []
    if self.arch == "x86_64" and getattr(self, "allow_x86_r11", True):
        if x86_max_need < 3:
            x86_scratch_extra.append("r11")
        if x86_max_need < 2:
            x86_scratch_extra.append("r10")
    if self.arch == "arm64":
        if not self.has_calls and self.allow_private_args:
            # Leaf private helpers on AArch64 allocate `x8, x9`, then `x7..x1`, keeping
            # `x10, x11` last (disjoint from callers' top-of-pool `x11, x10`) while still
            # keeping low arg regs (`x1..x5`) last for mixed leaf+non-leaf call graphs.
            base_caller_pool = ["x8", "x9", "x7", "x6", "x5", "x4", "x3", "x2", "x1", "x10", "x11"]
            assert len(base_caller_pool) == len(ARM_CALLER_POOL) and set(base_caller_pool) == set(ARM_CALLER_POOL)
        else:
            base_caller_pool = list(ARM_CALLER_POOL)
    elif not self.has_calls and self.allow_private_args:
        # Leaf private helpers on x86-64 allocate scratch regs (`r11`, `r10`) and low/entry arg regs
        # (`rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`) first, leaving `r9, r8, rcx, rdx` preserved for callers.
        base_caller_pool = (
            list(x86_scratch_extra)
            + [r for r in self.fn_arg_regs if r not in x86_scratch_extra]
            + [r for r in reversed(X86_CALLER_POOL) if r not in x86_scratch_extra and r not in self.fn_arg_regs]
        )
    else:
        base_caller_pool = list(X86_CALLER_POOL + x86_scratch_extra)
    caller_pool_all = base_caller_pool + [r for r in self.fn_arg_regs if r not in base_caller_pool]
    # On AArch64, v8..v15 are callee-saved (`vecIntact` in Core.lean) and remain untouched;
    # v0..v7 and v16..v29 (22 regs) are caller-saved vector registers (v30, v31 are scratch).
    vec4_pool_all = ([f"v{k}" for k in range(0, 8)] + [f"v{k}" for k in range(16, 30)]
                     if self.arch == "arm64"
                     else [f"xmm{k}" for k in range(1, 15)])
    # Use the three registers that overlap scratch space last. A kernel
    # with explicit register operands can use all 32 and need no scratch.
    vec16_pool_all = [f"zmm{k}" for k in (*range(16, 31), *range(1, 16), 31, 0)]

    # 1. Assign parameters: pass-through params preserved by their crossed callees stay in-place (zero copy/push!);
    # explicit `stack` parameters are stored to dedicated stack slots in the prologue so their entry registers stay free.
    kept_in_place = {}  # pname -> areg (unchanged across crossed calls)
    param_needs_copy = {
        pname: (False if pname in stack_params else _call_clob_for_param(pname, idx))
        for idx, (pname, _) in enumerate(self.params)
    }
    untouched_param_regs = {
        arg_regs[idx] for idx, (pname, _) in enumerate(self.params)
        if not param_needs_copy[pname] and pname not in stack_params
    }
    copied_src_regs = {
        arg_regs[idx] for idx, (pname, _) in enumerate(self.params)
        if param_needs_copy[pname]
    }
    # Union of callee clobbers across all calls for picking a safe caller-saved target for copied params.
    # For a recursive self-call, any `fn_arg_regs` slot not in `self_passthrough_regs` (including private
    # callee-saved arg regs overwritten by non-self callees or argument marshaling) may be clobbered.
    self_call_clob = (
        (default_clob | set(self.fn_arg_regs) | (self_non_self_clob - set(callee_pool_all)))
        - self_passthrough_regs
    )
    self._self_call_clob = self_call_clob

    def _clob_for_crossed(crossed, include_pass_through=True):
        if not crossed:
            return set()
        clob = set()
        for c in crossed:
            if c.name == self.fn_name:
                clob |= self_call_clob
            else:
                clob |= self.callee_clobbers.get(c.name, default_clob)
            c_regs = self.callee_arg_regs.get(c.name, c_abi_regs)
            for k in range(min(len(c.args), len(c_regs))):
                ae = c.args[k]
                if include_pass_through and isinstance(ae, Var) and kept_in_place.get(ae.name) == c_regs[k]:
                    continue
                clob.add(c_regs[k])
        return clob

    # First record pass-through / non-copied register params so copied params and locals know `kept_in_place`
    for idx, (pname, _) in enumerate(self.params):
        if not param_needs_copy[pname] and pname not in stack_params:
            kept_in_place[pname] = arg_regs[idx]

    copied_caller_taken = set()
    copied_callee_taken = set()
    overflow_params = []
    # 2c: On x86-64, a non-leaf private helper with no explicit `stack` budget prefers callee-saved
    # registers before caller-saved ones so callers keep `r9, r8, rcx, rdx, r11` across calls.
    prefer_callee_priv = (
        self.arch == "x86_64" and self.allow_private_args and not self.explicit_stack and self.has_calls
    )
    for idx, (pname, _) in enumerate(self.params):
        areg = arg_regs[idx]
        pty = self.param_types[pname]
        self.var_ty[pname] = pty
        if pname in stack_params:
            continue
        if param_needs_copy[pname]:
            p_clob = _clob_for_crossed(self.var_crossed_calls.get(pname, ()))
            safe_caller = [
                r for r in caller_pool_all
                if r not in p_clob and r not in untouched_param_regs and r not in copied_src_regs
                and r not in copied_caller_taken and r not in self_passthrough_regs
            ]
            safe_callee = [r for r in callee_pool_all if r not in p_clob and r not in copied_callee_taken]
            if prefer_callee_priv and safe_callee:
                cs = safe_callee[0]
                copied_callee_taken.add(cs)
                self.callee_saved.append(cs)
            elif safe_caller:
                cs = safe_caller[0]
                copied_caller_taken.add(cs)
            elif safe_callee:
                cs = safe_callee[0]
                copied_callee_taken.add(cs)
                self.callee_saved.append(cs)
            else:
                overflow_params.append((pname, areg))
                continue
            used_regs.add(cs)
            self.copied_params.append((pname, areg, cs))
            self.var_loc[pname] = ("reg", cs)
            self.var_map.append((pname, f"param ({pty})", cs, f"copied from {areg}"))
            continue
        used_regs.add(areg)
        self.var_loc[pname] = ("reg", areg)
        self.var_map.append((pname, f"param ({pty})", areg, ""))

    if overflow_params:
        pname, areg = overflow_params[0]
        crossed_names = sorted({
            c.name for pn, _ in overflow_params for c in self.var_crossed_calls.get(pn, ())
        })
        c_txt = f" ({', '.join(crossed_names)})" if crossed_names else ""
        line_no = self.stmts[0].line if self.stmts else 1
        fn_line = getattr(self, "fn_line", 1)
        param_raw_ty = dict(self.params)
        cold_candidates = [pn for pn, _ in overflow_params]
        occ_lines = []
        seen_occ = set()
        for idx_o, (p_occ, _) in enumerate(self.params):
            r_occ = arg_regs[idx_o]
            if p_occ not in stack_params and not param_needs_copy[p_occ] and self.var_crossed_calls.get(p_occ) and r_occ in all_callee_saved:
                seen_occ.add(p_occ)
                cold_candidates.append(p_occ)
                occ_lines.append(f"    {p_occ} = {r_occ} [parameter]")
        for p_occ, src_r, dst_r in self.copied_params:
            if p_occ in seen_occ:
                continue
            cold_candidates.append(p_occ)
            occ_lines.append(f"    {p_occ} = {dst_r} (from {src_r}) [parameter]")
        if len(overflow_params) == 1:
            hdr = (
                f"{self.src}: line {line_no}: parameter `{pname}` (in `{areg}`) is live across call(s){c_txt} "
                f"in fn `{self.fn_name}` on {self.arch}, which clobber `{areg}`, and no free call-preserved register remains "
                f"(silent stack spilling is disabled)"
            )
        else:
            p_desc = ", ".join(f"`{pn}` (in `{ar}`)" for pn, ar in overflow_params)
            hdr = (
                f"{self.src}: line {line_no}: parameters {p_desc} are live across call(s){c_txt} "
                f"in fn `{self.fn_name}` on {self.arch}, which clobber those registers, and no free call-preserved registers remain "
                f"(silent stack spilling is disabled)"
            )
        head_lines = [hdr]
        if occ_lines:
            head_lines.append("  call-preserved registers already occupied by earlier call-live parameters:")
            head_lines.extend(occ_lines)
        ex_p = cold_candidates[0]
        fix = [
            ("example",
             f"    - declare a parameter on the stack in the signature: "
             f"`frame({self.arch}) {ex_p}: ...`"),
            ("split", "    - or pass fewer parameters across the call / split into a smaller helper `fn`"),
        ]
        weight = _use_weights(self.stmts)
        p_idx = {pn: i for i, (pn, _) in enumerate(self.params)}
        movable_p = sorted(
            {pn for pn in cold_candidates if pn not in stack_params},
            key=lambda pn: (weight.get(pn, 0), p_idx.get(pn, 0)),
        )
        err = HLErr("\n".join(head_lines + ["  how to fix:"] + [t for _, t in fix]))
        err.no_register = {
            "fn": self.fn_name, "arch": self.arch, "head": head_lines, "fix": fix,
            "param_types": param_raw_ty,
            "movable": [(pn, fn_line, "param") for pn in movable_p],
        }
        raise err

    # Parameter registers stay in `caller_pool_avail` (except `self_passthrough_regs`, which stay
    # preserved across self-calls) and `callee_pool_all` stays intact, both guarded strictly by `interf`
    # so once a parameter dies, its register is deterministically reclaimed by later locals.
    caller_pool_avail = [r for r in caller_pool_all if r not in self_passthrough_regs]
    self._free_named_scalar_count = 0

    # 2. Local `buf` stack arrays (distinct aligned spans — never silently alias two declared
    #    buffers across loops/joins, which violates Core.lean's pre-loop FrameRun preservation).
    off = 0
    for bname, bsz, balign, _ in self.bufs:
        if balign > 1:
            off = (off + balign - 1) // balign * balign
        self.var_loc[bname] = ("buf", off)
        self.var_ty[bname] = "buf"
        self.var_map.append((bname, f"buf[{bsz}]", f"[sp+{off}]", f"align {balign}"))
        off += bsz
    buf_bytes_total = off

    # 2b. Dedicated 8-byte stack slots for explicit `stack` / `stack(arch)` scalar parameters
    for idx, (pname, _) in enumerate(self.params):
        if pname not in stack_params:
            continue
        areg = arg_regs[idx]
        pty = self.param_types[pname]
        off = (off + 7) // 8 * 8
        self.var_loc[pname] = ("spill", off)
        self.var_map.append((pname, f"stack param ({pty})", f"[sp+{off}]", f"from {areg}"))
        self.stack_param_spills.append((pname, areg))
        off += 8

    # 3. Deterministic greedy graph coloring in declaration order (zero silent spills; use `stack var` explicitly!)
    callee_used_set = set(self.callee_saved)
    proof_vars = set(getattr(self, "proof_clause_vars", ()))
    loop_mut_pre = set(getattr(self, "loop_mutated_pre_vars", ()))
    stack_budget = getattr(self, "stack_budget", None)

    call_origin = {}
    def _collect_call_origins(ss):
        for st in ss:
            if isinstance(st, LetStmt) and st.name.startswith("__call_") and isinstance(st.expr, Call):
                call_origin[st.name] = (st.expr.name, st.line)
            elif isinstance(st, IfStmt):
                _collect_call_origins(st.then_body)
                _collect_call_origins(st.else_body)
            elif isinstance(st, (WhileStmt, ForStmt, BlockStmt)):
                _collect_call_origins(st.body)
    _collect_call_origins(self.stmts)

    def _pretty_var(v):
        if v in call_origin:
            cn, cl = call_origin[v]
            return f"result of {cn}(...)"
        if v.startswith("__call_"):
            return "nested call result"
        base = re.sub(r"^__inl_\d+_", "", v)
        base = re.sub(r"\$\d+$", "", base)
        return base

    def _x86_frame(size, extra_align=1):
        # SysV entry rsp is 8 mod 16. Align for an outgoing call or for
        # a slot that needs alignment, not just for using a ZMM register.
        align = extra_align >= 16 or any(b[2] >= 16 for b in self.bufs) or any(
            kind == 'spill' and self.var_ty[v] in ('u32x4', 'u32x16')
            for v, (kind, _) in self.var_loc.items()
        )
        unit = 16 if align else 8
        size = (size + unit - 1) // unit * unit
        if (self.has_calls or (size and align)) and (8 * len(self.callee_saved) + size + 8) % 16:
            size += 8
        return size

    def _est_local_stack(extra_bytes=0, extra_align=1):
        """Estimate local stack usage (callee-saves + bufs + stack vars + alignment/call slot)."""
        cur_off = off
        if extra_bytes > 0:
            cur_off = (cur_off + extra_align - 1) // extra_align * extra_align + extra_bytes
        if self.arch == "x86_64":
            return 8 * len(self.callee_saved) + _x86_frame(cur_off, extra_align) + (8 if self.has_calls else 0)
        save_slots = (1 if self.has_calls else 0) + len(self.callee_saved)
        sbytes = save_slots * 8
        spad = (sbytes + 15) // 16 * 16 if (sbytes > 0 and cur_off > 0) else sbytes
        tot = spad + cur_off
        if tot > 0:
            tot = (tot + 15) // 16 * 16
        return tot

    for_counters = _for_counters(self.stmts, set())
    declared = {nm: (k, line, mutable) for k, (nm, _, mutable, line) in enumerate(self.locals_order)}
    local_ty = {nm: ty for nm, ty, _, _ in self.locals_order}
    param_raw_ty = dict(self.params)
    param_idx = {pn: i for i, (pn, _) in enumerate(self.params)}
    fn_line = getattr(self, "fn_line", 1)

    def _movable(vnm):
        """A variable in a register that `stack` can be written before: a `let`/`var` local or a
        function parameter (scalar or `bytes`, not already on stack, not a loop counter or inline/call temp)."""
        if vnm in for_counters or vnm.startswith(("__inl_", "__call_")):
            return False
        if vnm in self.param_set:
            return vnm not in stack_params
        if vnm not in declared:
            return False
        if local_ty[vnm] in ("u32x4", "u32x16"):
            return vnm not in proof_vars and vnm not in loop_mut_pre
        return local_ty[vnm] in ("u64", "u32", "u8")

    def _refuse_spill(nm, ty, role, line, eligible_pool, live_pairs, across_call=False):
        disp = _pretty_var(nm)
        disp_tag = " (from inline fn)" if nm.startswith("__inl_") else ""
        slot_sz = 64 if ty == "u32x16" else (16 if ty == "u32x4" else 8)
        if nm in for_counters:
            what = f"the counter of `for {disp}`"
        elif nm.startswith("__call_"):
            cn = call_origin[nm][0] if nm in call_origin else None
            what = f"the return value of nested call `{cn}(...)`" if cn else "a nested call result"
        else:
            what = f"`{role} {disp}: {ty}`{disp_tag}"
        lines = [
            f"{self.src}: line {line}: {what} has no free register in fn `{self.fn_name}` on {self.arch} "
            f"(all {len(eligible_pool)} eligible registers are occupied; silent stack spilling is disabled)"
        ]
        if nm.startswith("__call_"):
            cn = call_origin[nm][0] if nm in call_origin else "f"
            lines.append(
                f"  nested-call temporary: the return value of `{cn}(...)` is live across another call "
                f"(e.g. `outer({cn}(...), g(...))`); bind `frame({self.arch}) let t = {cn}(...)` in a separate statement before the outer call"
            )
        if across_call:
            callees = sorted({c.name for c in self.var_crossed_calls.get(nm, ())})
            c_txt = f" to {', '.join(callees)}" if callees else ""
            lines.append(
                f"  call-live constraint: `{disp}` is live across call(s){c_txt}, "
                f"so only call-preserved registers ({', '.join(eligible_pool)}) are eligible"
            )
            if self.arch == "x86_64" and len(eligible_pool) < len(X86_CALLEE_SAVED):
                big = [cn for cn in callees if len(self.callee_arg_regs.get(cn, ())) > 6]
                if big:
                    lines.append(
                        f"  x86_64 argument-register pressure: helper(s) {', '.join(big)} take >6 arguments, consuming "
                        f"call-preserved registers (rbx/rbp/r12..) at the call site; pass related values as one record (1 register) or keep helpers <= 6 args"
                    )
        is_vec = ty in ("u32x4", "u32x16")
        if is_vec and nm in proof_vars:
            lines.append(f"  proof-clause constraint: vector `{disp}` cannot be named as a `frame var` in linear proof clauses")
        elif is_vec and nm in loop_mut_pre:
            lines.append(f"  loop-frame constraint: vector `{disp}` is declared before a runtime loop and written inside it")
        safe_live = []
        safe_param = []
        live_lines = []
        if live_pairs:
            live_lines.append("  simultaneously live variables:")
            for vnm, vreg in live_pairs:
                tags = []
                if vnm in self.live_across_call:
                    vc = sorted({c.name for c in self.var_crossed_calls.get(vnm, ())})
                    tags.append("across call: " + ",".join(vc) if vc else "across call")
                vty = self.var_ty.get(vnm, ty)
                v_is_vec = vty in ("u32x4", "u32x16")
                in_proof = vnm in proof_vars
                in_loop_mut = vnm in loop_mut_pre
                if in_proof:
                    tags.append("in proof clause")
                if in_loop_mut:
                    tags.append("mutated in loop")
                is_param = vnm in self.param_set
                can_spill_v = (not v_is_vec or (not in_proof and not in_loop_mut)) and not vnm.startswith(("__inl_", "__call_"))
                if vnm in for_counters:
                    tags.append("counter of a `for`")
                elif is_param:
                    tags.append("buffer parameter" if getattr(self, "param_types", {}).get(vnm) == "bytes" else "parameter")
                    safe_param.append(_pretty_var(vnm))
                elif can_spill_v:
                    tags.append("safe for frame var")
                    safe_live.append((_pretty_var(vnm), vty))
                vdisp = _pretty_var(vnm) + (" (inlined)" if vnm.startswith("__inl_") else "")
                t_str = f" [{'; '.join(tags)}]" if tags else ""
                live_lines.append(f"    {vdisp} = {vreg}{t_str}")
        cur_stk = _est_local_stack(0, 1)
        next_stk = _est_local_stack(slot_sz, slot_sz)
        delta_stk = next_stk - cur_stk
        can_use_stack = True
        if stack_budget is not None:
            rem_stk = stack_budget - cur_stk
            if rem_stk < delta_stk:
                can_use_stack = False
                lines.append(
                    f"  stack budget constraint: {cur_stk} B already used of explicit `stack({stack_budget})` "
                    f"({max(0, rem_stk)} B remaining after callee-saves/frame overhead; a `{ty}` stack slot needs +{delta_stk} B -> {next_stk} B > {stack_budget} B)"
                )
            else:
                lines.append(
                    f"  stack budget: {cur_stk} B used of explicit `stack({stack_budget})` "
                    f"({rem_stk} B remaining; a `{ty}` stack slot uses +{delta_stk} B -> {next_stk} B)"
                )
        # What to do about it, each with what kind of advice it is: a report that gives the declarations to
        # move (`ode_hl.say_without_a_register`) leaves out the `example`, which names one variable.
        fix = [
            ("narrow", "    - narrow an earlier `let` lifetime (move it closer to use or inside the branch that uses it)"),
            ("split", "    - reuse an existing `var` or split a sub-computation into a private helper `fn` (with its own register pool)"),
        ]
        can_spill_self = ((not is_vec or (nm not in proof_vars and nm not in loop_mut_pre))
                          and not nm.startswith(("__inl_", "__call_")) and nm not in for_counters)
        if not can_use_stack:
            fix.append(("no-room",
                f"    - do NOT add another `frame` local here (the fixed `stack({stack_budget})` budget has only {max(0, stack_budget - cur_stk)} B left); "
                f"reduce simultaneously live variables or stage computations sequentially"
            ))
        elif safe_live:
            eg_nm, eg_ty = safe_live[-1]
            fix.append(("example",
                f"    - or move a live local variable to the stack"
                + ("" if eg_ty in ("u32x4", "u32x16") else " (a scalar `frame var` / `frame let` works in loops, across `join`, and in `invariant`)")
                + f": `frame({self.arch}) var {eg_nm}: {eg_ty} := ...`"
            ))
        elif safe_param:
            eg_p = safe_param[0]
            fix.append(("parameter",
                f"    - or declare a parameter on the stack in the signature: "
                f"`frame({self.arch}) {eg_p}: ...`"
            ))
        elif can_spill_self:
            fix.append(("example",
                f"    - or declare `{disp}` explicitly on the stack: "
                f"`frame({self.arch}) var {disp}: {ty} := ...` (or `frame var {disp}: {ty} := ...`)"
            ))
        else:
            fix.append(("none",
                "    - note: none of the live locals above can become a `frame var`; "
                "factor the call or shorten live ranges across the call"
            ))
        if self.arch == "x86_64" and can_use_stack and (safe_live or safe_param or can_spill_self):
            fix.append(("note",
                f"    - note: `x86_64` has fewer registers for variables ({len(X86_CALLER_POOL) + len(X86_CALLEE_SAVED)} scalars, "
                f"{len(X86_CALLEE_SAVED)} of them kept across any call; {len(vec4_pool_all)} `xmm`) than `arm64` "
                f"({len(ARM_CALLER_POOL) + 1 + len(ARM_CALLEE_SAVED)} scalars, {len(ARM_CALLEE_SAVED)} kept across any call; 22 NEON); "
                "`frame(x86_64) var` (or `frame(x86_64)` on a parameter) frees registers on x86-64 with zero cost on arm64"
            ))
        # The declarations that `stack` can be written before to make room: this one, and those alive with it
        # in a register it could have; locals before parameters (least used first, then declaration order).
        weight = _use_weights(self.stmts)
        movable_names = sorted(
            {v for v in [nm] + [v for v, _ in live_pairs] if _movable(v)},
            key=lambda v: (1 if v in self.param_set else 0, weight.get(v, 0),
                           param_idx.get(v, 0) if v in self.param_set else declared[v][0]),
        )
        movable = [
            (v, fn_line, "param") if v in self.param_set
            else (_pretty_var(v), declared[v][1], "var" if declared[v][2] else "let")
            for v in movable_names
        ]
        err = HLErr("\n".join(lines + ["  how to fix:"] + [text for _, text in fix] + live_lines))
        err.no_register = {
            "fn": self.fn_name, "arch": self.arch, "head": lines + live_lines, "fix": fix,
            "param_types": param_raw_ty,
            "movable": movable,
        }
        raise err

    # Stack-slot interference guard for `Core.lean`'s `first.frame` loop invariant:
    # any `stack var` written before a `while`/`for` loop must never share its stack slot
    # with a `stack var` written inside that loop (so loop-header `first.frame` cells stay intact).
    stack_interf = {nm: set() for nm in self.stack_vars}
    self._stack_interf = stack_interf
    if self.stack_vars:
        def _collect_stack_writes(body):
            out = set()
            for st in body:
                if isinstance(st, LetStmt) and st.name in self.stack_vars:
                    out.add(st.name)
                elif isinstance(st, AssignStmt) and st.target in self.stack_vars:
                    out.add(st.target)
                elif isinstance(st, IfStmt):
                    out |= _collect_stack_writes(st.then_body)
                    out |= _collect_stack_writes(st.else_body)
                elif isinstance(st, (WhileStmt, ForStmt, BlockStmt)):
                    if isinstance(st, ForStmt) and st.var in self.stack_vars:
                        out.add(st.var)
                    out |= _collect_stack_writes(st.body)
            return out

        def _walk_stack_order(body, prior):
            cur = set(prior)
            for st in body:
                if isinstance(st, LetStmt) and st.name in self.stack_vars:
                    cur.add(st.name)
                elif isinstance(st, AssignStmt) and st.target in self.stack_vars:
                    cur.add(st.target)
                elif isinstance(st, IfStmt):
                    t_out = _walk_stack_order(st.then_body, cur)
                    e_out = _walk_stack_order(st.else_body, cur)
                    cur = t_out | e_out
                elif isinstance(st, (WhileStmt, ForStmt)):
                    in_loop = _collect_stack_writes(st.body)
                    if isinstance(st, ForStmt) and st.var in self.stack_vars:
                        in_loop.add(st.var)
                    for pre_v in cur:
                        for lp_v in in_loop:
                            if pre_v != lp_v:
                                stack_interf[pre_v].add(lp_v)
                                stack_interf[lp_v].add(pre_v)
                    _walk_stack_order(st.body, cur)
                    cur |= in_loop
                elif isinstance(st, BlockStmt):
                    cur = _walk_stack_order(st.body, cur)
            return cur

        _walk_stack_order(self.stmts, set())

    stack_slots = []  # [(slot_off, slot_sz, [var_names])]

    # Color call-crossing scalar register locals BEFORE non-crossing locals so non-crossing locals
    # never consume the limited callee-saved registers needed by variables live across a call.
    alloc_order = sorted(
        self.locals_order,
        key=lambda it: 0 if (
            it[0] not in self.stack_vars and it[1] in ("u64", "u32", "u8") and self.var_crossed_calls.get(it[0])
        ) else 1,
    )

    for nm, ty, mutable, line in alloc_order:
        self.var_ty[nm] = ty
        role = "var" if mutable else "let"
        if nm in self.stack_vars:
            if ty == "u32x16":
                if self.arch != "x86_64":
                    raise HLErr(f"{self.src}: `u32x16` is only available on `x86_64` (AVX-512)")
                self.uses_zmm = True
                sz = 64
            elif ty == "u32x4":
                sz = 16
            elif ty in ("u64", "u32", "u8"):
                sz = 8
            else:
                raise HLErr(f"{self.src}: line {line}: unsupported stack variable type `{ty}` for `{nm}`")
            forb_stk = interf.get(nm, set()) | stack_interf.get(nm, set())
            reused_off = None
            for s_off, s_sz, members in stack_slots:
                if s_sz == sz and all(m not in forb_stk for m in members):
                    members.append(nm)
                    reused_off = s_off
                    break
            if reused_off is not None:
                self.var_loc[nm] = ("spill", reused_off)
                self.var_map.append((nm, f"stack {role} {ty}", f"[sp+{reused_off}]", "stack var"))
            else:
                off = (off + sz - 1) // sz * sz
                stack_slots.append((off, sz, [nm]))
                self.var_loc[nm] = ("spill", off)
                self.var_map.append((nm, f"stack {role} {ty}", f"[sp+{off}]", "stack var"))
                off += sz
            continue

        forbidden = set()
        for nb in interf.get(nm, ()):
            if nb in self.var_loc and self.var_loc[nb][0] == "reg":
                r = self.var_loc[nb][1]
                forbidden.add(r)
                # On x86-64, `xmmK` and `zmmK` alias the same physical vector register
                # (a 128-bit VEX write to `xmmK` zeroes bits 128..511 of `zmmK`).
                if r.startswith("xmm") and r[3:].isdigit():
                    forbidden.add("zmm" + r[3:])
                elif r.startswith("zmm") and r[3:].isdigit():
                    forbidden.add("xmm" + r[3:])

        if ty in ("u64", "u32", "u8"):
            # Exact per-variable call clobbers: use call-safe caller-saved regs FIRST (0 pushes!),
            # except non-leaf x86-64 private helpers without explicit `stack`, which save callee-saved
            # regs first so callers preserve `r9, r8, rcx, rdx, r11` across calls.
            crossed = self.var_crossed_calls.get(nm, ())
            across_call = bool(crossed)
            if across_call:
                nm_clob = _clob_for_crossed(crossed)
                safe_caller = [r for r in caller_pool_avail if r not in nm_clob]
                safe_callee = [r for r in callee_pool_all if r not in nm_clob]
                order = (safe_callee + safe_caller) if prefer_callee_priv else (safe_caller + safe_callee)
            else:
                order = (callee_pool_all + caller_pool_avail) if prefer_callee_priv else (caller_pool_avail + callee_pool_all)
            reg = next((r for r in order if r not in forbidden), None)
            if reg is not None:
                if reg in callee_pool_all and reg not in callee_used_set:
                    callee_used_set.add(reg)
                    self.callee_saved.append(reg)
                used_regs.add(reg)
                self.var_loc[nm] = ("reg", reg)
                self.var_map.append((nm, f"{role} {ty}", reg, ""))
            else:
                live_pairs = [
                    (nb, self.var_loc[nb][1])
                    for nb in sorted(interf.get(nm, ()))
                    if nb in self.var_loc and self.var_loc[nb][0] == "reg" and self.var_loc[nb][1] in order
                ]
                _refuse_spill(nm, ty, role, line, order, live_pairs, across_call=across_call)
        elif ty == "u32x4":
            if self.var_crossed_calls.get(nm):
                crossed_names = ", ".join(sorted({c.name for c in self.var_crossed_calls[nm]}))
                raise HLErr(
                    f"{self.src}: line {line}: vector variable `{role} {nm}: u32x4` is live across call(s) "
                    f"({crossed_names}) on {self.arch}, where vector registers are caller-saved; "
                    f"declare `frame({self.arch}) {role} {nm}: u32x4` so it is preserved across the call"
                )
            vreg = next((r for r in vec4_pool_all if r not in forbidden), None)
            if vreg is not None:
                self.var_loc[nm] = ("reg", vreg)
                self.var_map.append((nm, f"{role} u32x4", vreg, ""))
            else:
                live_pairs = [
                    (nb, self.var_loc[nb][1])
                    for nb in sorted(interf.get(nm, ()))
                    if nb in self.var_loc and self.var_loc[nb][0] == "reg" and self.var_loc[nb][1] in vec4_pool_all
                ]
                _refuse_spill(nm, ty, role, line, vec4_pool_all, live_pairs)
        elif ty == "u32x16":
            if self.arch != "x86_64":
                raise HLErr(f"{self.src}: `u32x16` is only available on `x86_64` (AVX-512)")
            if self.var_crossed_calls.get(nm):
                crossed_names = ", ".join(sorted({c.name for c in self.var_crossed_calls[nm]}))
                raise HLErr(
                    f"{self.src}: line {line}: vector variable `{role} {nm}: u32x16` is live across call(s) "
                    f"({crossed_names}) on {self.arch}, where vector registers are caller-saved; "
                    f"declare `frame({self.arch}) {role} {nm}: u32x16` so it is preserved across the call"
                )
            self.uses_zmm = True
            vreg = next((r for r in vec16_pool_all if r not in forbidden), None)
            if vreg is not None:
                self.var_loc[nm] = ("reg", vreg)
                self.var_map.append((nm, f"{role} u32x16", vreg, ""))
            else:
                live_pairs = [
                    (nb, self.var_loc[nb][1])
                    for nb in sorted(interf.get(nm, ()))
                    if nb in self.var_loc and self.var_loc[nb][0] == "reg" and self.var_loc[nb][1] in vec16_pool_all
                ]
                _refuse_spill(nm, ty, role, line, vec16_pool_all, live_pairs)
        else:
            raise HLErr(f"{self.src}: line {line}: unsupported register variable type `{ty}` for `{nm}`")

    self.spills = 0
    self._alloc_scratch_regs = (used_regs & set(X86_SCRATCH)) if self.arch == "x86_64" else set()
    self._free_caller_regs = [r for r in caller_pool_avail if r not in used_regs]
    all_named_scalar = set(caller_pool_all) | set(callee_pool_all)
    self._free_named_scalar_count = len(all_named_scalar - used_regs)

    # Ensure any callee-saved register overwritten to marshal extra arguments of a private >6-param helper
    # is saved & restored in this caller's prologue/epilogue (and prevent tail-jump epilogue clobbering).
    if self.callee_arg_regs:
        extra_marshal_saved = []
        for c in all_call_nodes:
            c_regs = self.callee_arg_regs.get(c.name)
            if not c_regs:
                continue
            for r in c_regs[:len(c.args)]:
                if r in callee_pool_all:
                    if r not in callee_used_set:
                        callee_used_set.add(r)
                        self.callee_saved.append(r)
                    extra_marshal_saved.append(r)
        if extra_marshal_saved:
            self.has_calls = True

    # Preserve any caller-requested extra registers (`calling { preserves_all }` or explicit preserves)
    # by saving & restoring them in prologue/epilogue through the same `callee_saved` mechanism.
    for r in getattr(self, "extra_preserves", ()):
        if r not in ("rsp", "sp", "x30") and r not in callee_used_set:
            callee_used_set.add(r)
            self.callee_saved.append(r)

    # Single source of truth with emission (`ode_hl.py`): if any syntactic tail call must lower as
    # an ordinary `call`/`bl` (e.g. `preserves_all` / `extra_preserves`, local `buf` argument, or
    # callee-saved arg marshal), reserve the return-address slot (`x30` on AArch64) and call stack
    # alignment before computing frame layout.
    if not self.has_calls:
        for c in all_call_nodes:
            if not tail_call_eligible(c, self):
                self.has_calls = True
                break

    # 4. Exact stack frame layout & alignment
    stack_var_bytes_total = max(0, off - buf_bytes_total)
    if self.arch == "x86_64":
        push_bytes = 8 * len(self.callee_saved)
        self.frame_bytes = _x86_frame(off)
        self.total_stack = push_bytes + self.frame_bytes + (8 if self.has_calls else 0)
        self.stack_breakdown = {
            "callee_saved_bytes": push_bytes,
            "buf_bytes": buf_bytes_total,
            "stack_var_bytes": stack_var_bytes_total,
            "align_and_call_bytes": max(0, self.total_stack - push_bytes - buf_bytes_total - stack_var_bytes_total),
            "local_total": self.total_stack,
        }
    else:
        # AArch64: save x30 (if has_calls) + callee_saved scalars + local frame.
        save_slots = (1 if self.has_calls else 0) + len(self.callee_saved)
        save_bytes = save_slots * 8
        save_pad = (save_bytes + 15) // 16 * 16 if (save_bytes > 0 and off > 0) else save_bytes
        if buf_bytes_total > 4095 and off > buf_bytes_total:
            # Pack scalar/vector stack spills before large local `buf`s so `[sp, N]` stays within AArch64's 32760 limit.
            cur = save_pad
            for nm, (kind, _) in list(self.var_loc.items()):
                if kind == "spill":
                    al = 16 if self.var_ty.get(nm) == "u32x4" else 8
                    sz = 16 if self.var_ty.get(nm) == "u32x4" else 8
                    cur = (cur + al - 1) // al * al
                    self.var_loc[nm] = ("spill", cur)
                    cur += sz
            for bname, bsz, balign, _ in self.bufs:
                cur = (cur + balign - 1) // balign * balign
                self.var_loc[bname] = ("buf", cur)
                cur += bsz
            self.var_map = [
                (nm, role, f"[sp+{self.var_loc[nm][1]}]" if self.var_loc[nm][0] in ("buf", "spill") else loc, note)
                for nm, role, loc, note in self.var_map
            ]
            tot = cur
        else:
            if save_pad > 0 and off > 0:
                # shift buf/spill offsets by save_pad
                for nm, (kind, o) in list(self.var_loc.items()):
                    if kind in ("buf", "spill"):
                        self.var_loc[nm] = (kind, o + save_pad)
                self.var_map = [
                    (nm, role, f"[sp+{self.var_loc[nm][1]}]" if self.var_loc[nm][0] in ("buf", "spill") else loc, note)
                    for nm, role, loc, note in self.var_map
                ]
            tot = save_pad + off
        if tot > 0:
            tot = (tot + 15) // 16 * 16
        self.frame_bytes = tot
        self.total_stack = tot
        self.stack_breakdown = {
            "callee_saved_bytes": save_bytes,
            "buf_bytes": buf_bytes_total,
            "stack_var_bytes": stack_var_bytes_total,
            "align_and_call_bytes": max(0, self.total_stack - save_bytes - buf_bytes_total - stack_var_bytes_total),
            "local_total": self.total_stack,
        }



def tail_call_eligible(expr, lowerer):
    """Single source of truth for whether `return f(...)` lowers as a tail jump (`jmp`/`b`).
    Shared by frame planning (`allocate_vars`) and emission (`ode_hl.py`)."""
    if not _expr_is_tail_call(expr, lowerer.fn_names, lowerer.fn_name):
        return False
    if lowerer.extra_preserves:
        return False
    c_abi_regs = ARM_ARGS if lowerer.arch == "arm64" else X86_ARGS
    c_arg_regs = lowerer.callee_arg_regs.get(expr.name, c_abi_regs)
    if any(r in lowerer.callee_saved for r in c_arg_regs[:len(expr.args)]):
        return False
    if any(lowerer.var_loc.get(v, (None,))[0] == "buf" for v in _used_vars_expr(expr)):
        return False
    return True


def _compute_clobbered_regs(asm_lines, arch, callee_saved, callee_clobbers, self_name=None, self_preserved=(), has_return=True):
    """Return exact set of GPRs modified (and not restored) by `asm_lines`."""
    ret_reg = "x0" if arch == "arm64" else "rax"
    clob = {ret_reg} if has_return else set()
    saved = set(callee_saved)
    self_pres = set(self_preserved)
    reg_set = (set(ARM_ARGS + ARM_SCRATCH + ARM_CALLER_POOL + ARM_CALLEE_SAVED)
               if arch == "arm64"
               else set(X86_ARGS + X86_SCRATCH + X86_CALLER_POOL + X86_CALLEE_SAVED))
    r32_to_64 = {v: k for k, v in X86_REG32.items()}
    r8_to_64 = {v: k for k, v in X86_REG8.items()}
    for s in iter_real_asm(asm_lines):
        if s in ("ret", "vzeroupper"):
            continue
        m_call = re.match(r"^(?:call|bl|jmp|b)\s+([A-Za-z_]\w*)$", s)
        if m_call:
            cn = m_call.group(1)
            if cn in callee_clobbers:
                clob |= (callee_clobbers[cn] - saved)
            else:
                def_c = (set(ARM_ARGS + ARM_SCRATCH + ARM_CALLER_POOL) if arch == "arm64"
                         else set(X86_ARGS + X86_SCRATCH + X86_CALLER_POOL))
                clob |= (def_c - saved - (self_pres if cn == self_name else set()))
            continue
        if s.startswith(("cmp ", "j", "b.", "push ", "pop ", "str ", "strb ", "st1 ", "stnp ", "prfm ", "prefetcht0 ", "prefetchnta ", "vmovdqu [", "vmovdqu32 [", "vmovntdq [", "mov byte ptr", "mov dword ptr", "mov qword ptr")):
            continue
        # x86-64 one-operand multiply/divide writes implicit `rdx:rax` (or `ax` for 8-bit operands),
        # never its explicit source operand (whether register or memory).
        if arch == "x86_64" and "," not in s:
            m_md = re.match(r"^(?:mul|imul|div|idiv)\s+(.+)$", s)
            if m_md:
                op_s = m_md.group(1).strip()
                is_byte = op_s.startswith("byte ptr") or op_s in r8_to_64
                for imp_r in (("rax",) if is_byte else ("rax", "rdx")):
                    if imp_r not in saved:
                        clob.add(imp_r)
                continue
        # First operand of `op dst, ...` or `dst := ...`
        m_as = re.match(r"^([a-z0-9]+)\s*:=", s)
        if m_as:
            tok = m_as.group(1)
        else:
            m_op = re.match(r"^[a-z0-9.]+\s+([a-z0-9]+)\b", s)
            tok = m_op.group(1) if m_op else ""
        if arch == "arm64" and tok.startswith("w") and tok[1:].isdigit():
            tok = "x" + tok[1:]
        elif arch == "x86_64":
            tok = r32_to_64.get(tok, r8_to_64.get(tok, tok))
        if tok in reg_set and tok not in saved:
            clob.add(tok)
    return clob


def _build_auto_calling(params, arch, clobbered, has_return=True, arg_regs=None):
    """Build an Ode 2.0 `calling { args(...) [ret(...)] preserves(...) }` block advertising every preserved GPR."""
    c_abi_regs = ARM_ARGS if arch == "arm64" else X86_ARGS
    use_args = arg_regs if arg_regs is not None else c_abi_regs
    ret_reg = "x0" if arch == "arm64" else "rax"
    all_pres = (
        ["x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29",
         "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15"]
        if arch == "arm64"
        else ["rbx", "rbp", "r12", "r13", "r14", "r15", "rax", "rdi", "rsi", "rdx", "rcx", "r8", "r9", "r10", "r11"]
    )
    pres = [r for r in all_pres if r not in clobbered and (not has_return or r != ret_reg)]
    if not pres and len(params) <= len(c_abi_regs):
        return None
    in_parts = ", ".join(f"{p[0]} = {use_args[i]}" for i, p in enumerate(params))
    lines = ["calling {"]
    if in_parts:
        lines.append(f"    args({in_parts})")
    if has_return:
        lines.append(f"    ret({ret_reg})")
    if pres:
        lines.append(f"    preserves({', '.join(pres)})")
    lines.append("}")
    return "\n".join(lines)


