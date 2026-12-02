#!/usr/bin/env python3
"""High-Level Ode Phase 4: Liveness, Interference, Deterministic Reg/Stack Allocation & Calling Conv."""
import re
from hl_ast import (
    HLErr, Num, Var, IndexLoad, BinOp, Cmp, BoolOp, NotOp, Select, Call,
    LetStmt, BufStmt, AssignStmt, StoreStmt, IfStmt, WhileStmt, ForStmt,
    ReturnStmt, BreakStmt, ContinueStmt, JoinStmt, CheckStmt, ExprStmt, BlockStmt,
    X86_ARGS, X86_PRIVATE_ARGS, X86_SCRATCH, X86_CALLER_POOL, X86_CALLEE_SAVED, X86_REG32, X86_REG8,
    ARM_ARGS, ARM_PRIVATE_ARGS, ARM_SCRATCH, ARM_CALLER_POOL, ARM_CALLEE_SAVED,
    _VEC4_INTRINSICS, _VEC16_INTRINSICS, _calls_a_fn,
    _is_on_stack, _used_vars_expr, _has_real_call_expr, _collect_real_calls_expr,
    _expr_is_tail_call, _stmts_always_exit, _clobber_sensitive_vars,
)


def _analyze_calls_and_vars(stmts, param_names, fn_names, self_name=None, arch=None, written_vars=None):
    """Collect declared locals, inferred types, explicit stack vars, buffers, and exact per-variable crossed non-tail calls."""
    locals_order = []   # [(name, ty, mutable, line)]
    local_types = {}
    stack_vars = set()  # names declared with explicit `stack var` / `stack let`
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
        for idx, st in enumerate(body):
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
                if _has_real_call_expr(st.lo, fn_names) or _has_real_call_expr(st.hi, fn_names):
                    has_non_tail_call[0] = True
                walk(st.body)
            elif isinstance(st, ReturnStmt):
                if st.expr is not None and _has_real_call_expr(st.expr, fn_names):
                    if not _expr_is_tail_call(st.expr, fn_names, self_name):
                        has_non_tail_call[0] = True
            elif isinstance(st, ExprStmt):
                if _has_real_call_expr(st.expr, fn_names):
                    has_non_tail_call[0] = True

    walk(stmts)
    # Exact backward liveness across non-tail calls (fixed point):
    # tracks the exact set of Call nodes each variable is live across!
    if has_non_tail_call[0]:
        param_set = set(param_names)
        wvars = set(written_vars) if written_vars is not None else set()
        # Local scalar/vector variables and mutated parameters are emitted by their machine register
        # in `place` clauses, so proof-clause mentions keep them live across calls.
        # Read-only contract parameters are bound to entry symbols by Core.lean and stay out of this set.
        reg_tracked = {nm for nm, ty in local_types.items() if ty != "buf"} | (param_set & wvars)

        def spec_vars(s):
            if not s:
                return set()
            return {
                tok for tok in re.findall(r"\b[A-Za-z_]\w*(?:\$\d+)?\b", s)
                if tok in reg_tracked
            }

        def loop_clause_vars(st):
            cv = set()
            for m in st.maintains:
                cv |= spec_vars(m)
            for _, _, is_, rs_ in st.writes:
                cv |= spec_vars(is_) | spec_vars(rs_)
            cv |= spec_vars(st.decreases)
            return cv

        def backward(body, live_out, brk_live=frozenset(), cont_live=frozenset()):
            live = set(live_out)
            for st in reversed(body):
                if isinstance(st, ReturnStmt):
                    if st.expr is None:
                        live = set()
                    elif _expr_is_tail_call(st.expr, fn_names, self_name):
                        live = _used_vars_expr(st.expr)
                    else:
                        cs = _collect_real_calls_expr(st.expr, fn_names)
                        if cs and not isinstance(st.expr, Call):
                            record_crossed(_used_vars_expr(st.expr), cs)
                        live = _used_vars_expr(st.expr)
                elif isinstance(st, BreakStmt):
                    live = set(brk_live)
                elif isinstance(st, ContinueStmt):
                    live = set(cont_live)
                elif isinstance(st, BufStmt):
                    pass
                elif isinstance(st, JoinStmt):
                    for f in st.facts:
                        live |= spec_vars(f)
                    for _, _, is_, rs_ in getattr(st, "_carried_writes", ()):
                        live |= spec_vars(is_) | spec_vars(rs_)
                    for f in getattr(st, "_carried_facts", ()):
                        live |= spec_vars(f)
                elif isinstance(st, CheckStmt):
                    for f in st.facts:
                        live |= spec_vars(f)
                elif isinstance(st, LetStmt):
                    after = live - {st.name}
                    if st.expr is not None:
                        cs = _collect_real_calls_expr(st.expr, fn_names)
                        if cs:
                            extra = _used_vars_expr(st.expr) if not isinstance(st.expr, Call) else set()
                            record_crossed(after | extra, cs)
                        live = after | _used_vars_expr(st.expr)
                    else:
                        live = after
                elif isinstance(st, AssignStmt):
                    after = (live - {st.target}) if st.op == ":=" else (live | {st.target})
                    cs = _collect_real_calls_expr(st.expr, fn_names)
                    if cs:
                        extra = _used_vars_expr(st.expr) if not isinstance(st.expr, Call) else set()
                        record_crossed(after | extra, cs)
                    live = after | _used_vars_expr(st.expr)
                elif isinstance(st, StoreStmt):
                    cs = _collect_real_calls_expr(st.idx, fn_names) + _collect_real_calls_expr(st.expr, fn_names)
                    if cs:
                        record_crossed(live | {st.buf} | _used_vars_expr(st.idx) | _used_vars_expr(st.expr), cs)
                    live = live | {st.buf} | _used_vars_expr(st.idx) | _used_vars_expr(st.expr)
                elif isinstance(st, ExprStmt):
                    cs = _collect_real_calls_expr(st.expr, fn_names)
                    if cs:
                        extra = _used_vars_expr(st.expr) if not isinstance(st.expr, Call) else set()
                        record_crossed(live | extra, cs)
                    live = live | _used_vars_expr(st.expr)
                elif isinstance(st, IfStmt):
                    lt = backward(st.then_body, live, brk_live, cont_live)
                    le = backward(st.else_body, live, brk_live, cont_live)
                    cs = _collect_real_calls_expr(st.cond, fn_names)
                    if cs:
                        record_crossed(lt | le | _used_vars_expr(st.cond), cs)
                    live = lt | le | _used_vars_expr(st.cond)
                elif isinstance(st, WhileStmt):
                    cv = loop_clause_vars(st)
                    cur_in = set(live) | cv | _used_vars_expr(st.cond)
                    while True:
                        prev_in = set(cur_in)
                        b_in = backward(st.body, cur_in, brk_live=live, cont_live=cur_in)
                        cs = _collect_real_calls_expr(st.cond, fn_names)
                        if cs:
                            record_crossed(b_in | cur_in | _used_vars_expr(st.cond), cs)
                        cur_in = cur_in | b_in | cv | _used_vars_expr(st.cond)
                        if cur_in == prev_in:
                            break
                    backward(st.body, cur_in, brk_live=live, cont_live=cur_in)
                    live = cur_in
                elif isinstance(st, ForStmt):
                    cv = loop_clause_vars(st)
                    cur_in = set(live) | cv | _used_vars_expr(st.hi) | {st.var}
                    while True:
                        prev_in = set(cur_in)
                        b_in = backward(st.body, cur_in, brk_live=live, cont_live=cur_in)
                        cur_in = cur_in | b_in | cv | _used_vars_expr(st.hi) | {st.var}
                        if cur_in == prev_in:
                            break
                    backward(st.body, cur_in, brk_live=live, cont_live=cur_in)
                    after_lo = cur_in - {st.var}
                    cs = _collect_real_calls_expr(st.lo, fn_names) + _collect_real_calls_expr(st.hi, fn_names)
                    if cs:
                        record_crossed(after_lo | _used_vars_expr(st.lo) | _used_vars_expr(st.hi), cs)
                    live = after_lo | _used_vars_expr(st.lo) | _used_vars_expr(st.hi)
            return live

        backward(stmts, set())
    return locals_order, local_types, stack_vars, bufs, has_non_tail_call[0], live_across_call, var_crossed_calls




def compute_interference(self):
    """Compute exact AST backward liveness and interference graph `interf[v]` for all locals and parameters.
    Two variables interfere iff one is live at a point where the other is defined/written,
    so disjoint `if/else` or early-return branches AND dead parameters freely release their registers!"""
    interf = {nm: set() for nm, _, _, _ in self.locals_order}
    for pn in self.param_names:
        interf.setdefault(pn, set())
    buf_names = {b[0] for b in self.bufs}
    for bn in buf_names:
        interf.setdefault(bn, set())
    tracked_set = set(interf.keys())
    vec_vars = {nm for nm, ty, _, _ in self.locals_order if ty in ("u32x4", "u32x16")}

    def add_interf(v, live_set):
        if v not in tracked_set:
            return
        for u in live_set:
            if u in tracked_set and u != v:
                interf[v].add(u)
                interf[u].add(v)

    def spec_vars(s):
        if not s:
            return set()
        # Unmodified contract parameters are bound to their entry symbols in `place` by Core.lean
        # and never need their entry machine register kept live across a loop!
        return {
            tok for tok in re.findall(r"\b[A-Za-z_]\w*(?:\$\d+)?\b", s)
            if tok in tracked_set and not (tok in self.param_set and tok not in self.fn_written_vars)
        }

    def back(body, live_out, brk_live=frozenset(), cont_live=frozenset()):
        live = set(live_out)
        for st in reversed(body):
            if isinstance(st, ReturnStmt):
                live = (_used_vars_expr(st.expr) & tracked_set) if st.expr is not None else set()
            elif isinstance(st, BreakStmt):
                live = set(brk_live)
            elif isinstance(st, ContinueStmt):
                live = set(cont_live)
            elif isinstance(st, BufStmt):
                add_interf(st.name, live)
                live = live - {st.name}
            elif isinstance(st, JoinStmt):
                for f in st.facts:
                    live |= spec_vars(f)
                for _, _, is_, rs_ in getattr(st, "_carried_writes", ()):
                    live |= spec_vars(is_) | spec_vars(rs_)
                for f in getattr(st, "_carried_facts", ()):
                    live |= spec_vars(f)
            elif isinstance(st, CheckStmt):
                for f in st.facts:
                    live |= spec_vars(f)
            elif isinstance(st, LetStmt):
                rhs_v = (_used_vars_expr(st.expr) & tracked_set) if st.expr is not None else set()
                clob_v = (_clobber_sensitive_vars(st.expr, is_vec=(st.name in vec_vars)) & tracked_set) if st.expr is not None else set()
                add_interf(st.name, live | clob_v)
                live = (live - {st.name}) | rhs_v
            elif isinstance(st, AssignStmt):
                rhs_v = _used_vars_expr(st.expr) & tracked_set
                if st.op == ":=":
                    add_interf(st.target, live | (_clobber_sensitive_vars(st.expr, is_vec=(st.target in vec_vars)) & tracked_set))
                    live = (live - {st.target}) | rhs_v
                else:
                    add_interf(st.target, live | rhs_v)
                    live = live | ({st.target} & tracked_set) | rhs_v
            elif isinstance(st, StoreStmt):
                live |= (({st.buf} | _used_vars_expr(st.idx) | _used_vars_expr(st.expr)) & tracked_set)
            elif isinstance(st, ExprStmt):
                live |= (_used_vars_expr(st.expr) & tracked_set)
            elif isinstance(st, IfStmt):
                lt = back(st.then_body, live, brk_live, cont_live)
                le = back(st.else_body, live, brk_live, cont_live) if st.else_body else set(live)
                live = lt | le | (_used_vars_expr(st.cond) & tracked_set)
            elif isinstance(st, WhileStmt):
                clause_v = set()
                for m in st.maintains: clause_v |= spec_vars(m)
                for _, _, is_, rs_ in st.writes: clause_v |= spec_vars(is_) | spec_vars(rs_)
                clause_v |= spec_vars(st.decreases)
                head_in = set(live) | clause_v | (_used_vars_expr(st.cond) & tracked_set)
                while True:
                    prev = set(head_in)
                    b_in = back(st.body, head_in, brk_live=live, cont_live=head_in)
                    head_in = head_in | b_in | clause_v | (_used_vars_expr(st.cond) & tracked_set)
                    if head_in == prev:
                        break
                back(st.body, head_in, brk_live=live, cont_live=head_in)
                live = head_in
            elif isinstance(st, ForStmt):
                clause_v = set()
                for m in st.maintains: clause_v |= spec_vars(m)
                for _, _, is_, rs_ in st.writes: clause_v |= spec_vars(is_) | spec_vars(rs_)
                clause_v |= spec_vars(st.decreases)
                hi_v = _used_vars_expr(st.hi) & tracked_set
                head_in = set(live) | clause_v | hi_v | ({st.var} & tracked_set)
                while True:
                    prev = set(head_in)
                    step_in = head_in | ({st.var} & tracked_set)
                    add_interf(st.var, head_in)
                    b_in = back(st.body, step_in, brk_live=live, cont_live=step_in)
                    head_in = head_in | b_in | clause_v | hi_v | ({st.var} & tracked_set)
                    if head_in == prev:
                        break
                step_in = head_in | ({st.var} & tracked_set)
                add_interf(st.var, head_in)
                back(st.body, step_in, brk_live=live, cont_live=step_in)
                live = (head_in - {st.var}) | (_used_vars_expr(st.lo) & tracked_set) | hi_v
        return live

    back(self.stmts, set())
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
        if (not self.allow_private_args) and len(self.params) <= len(priv_regs):
            raise HLErr(
                f"{self.src}: fn `{self.fn_name}` has {len(self.params)} parameters "
                f"(max {len(c_abi_regs)} in C-ABI registers; private Ode helper `fn`s allow up to {len(priv_regs)})"
            )
        raise HLErr(f"{self.src}: fn `{self.fn_name}` has {len(self.params)} parameters (max {len(arg_regs)} in registers)")
    self.fn_arg_regs = list(arg_regs[:len(self.params)])

    interf = compute_interference(self)
    self._interf = interf
    default_clob = (set(ARM_ARGS + ARM_SCRATCH + ARM_CALLER_POOL) if self.arch == "arm64"
                    else set(X86_ARGS + X86_SCRATCH + X86_CALLER_POOL))
    ret_reg = "x0" if self.arch == "arm64" else "rax"

    stack_params = set(getattr(self, "stack_params", ()))
    self.stack_param_spills = []  # [(pname, entry_reg)]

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
                    if c.name != self.fn_name and reg in self.callee_clobbers.get(c.name, default_clob):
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
                is_buf = (pty == "bytes" or (isinstance(pty, str) and pty.endswith("bytes")))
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
            if self.fn_name in self.callee_arg_regs:
                self.callee_arg_regs[self.fn_name] = list(chosen)

    # Gather all call nodes once (used for private self-recursive pass-through detection & extra marshal saves).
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
    _gather_calls(self.stmts)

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
            if c.name == self.fn_name and self_safe:
                continue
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
            return 1 + _x86_expr_need(e.idx)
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

    def _x86_stmts_need3(body):
        for st in body:
            if isinstance(st, (LetStmt, AssignStmt)):
                if _x86_expr_need(st.expr) >= 3:
                    return True
            elif isinstance(st, ReturnStmt):
                if st.expr is not None and not isinstance(st.expr, (Num, Var)):
                    if 1 + _x86_expr_need(st.expr) >= 3:
                        return True
            elif isinstance(st, StoreStmt):
                if 1 + _x86_expr_need(st.idx) + _x86_expr_need(st.expr) >= 3:
                    return True
            elif isinstance(st, ExprStmt):
                if _x86_expr_need(st.expr) >= 3:
                    return True
            elif isinstance(st, IfStmt):
                if _x86_expr_need(st.cond) >= 3 or _x86_stmts_need3(st.then_body) or _x86_stmts_need3(st.else_body):
                    return True
            elif isinstance(st, WhileStmt):
                if _x86_expr_need(st.cond) >= 3 or _x86_stmts_need3(st.body):
                    return True
            elif isinstance(st, ForStmt):
                if _x86_expr_need(st.lo) >= 3 or _x86_expr_need(st.hi) >= 3 or _x86_stmts_need3(st.body):
                    return True
            elif isinstance(st, BlockStmt):
                if _x86_stmts_need3(st.body):
                    return True
        return False

    x86_can_use_r11 = (
        self.arch == "x86_64"
        and getattr(self, "allow_x86_r11", True)
        and not _x86_stmts_need3(self.stmts)
    )
    base_caller_pool = list(ARM_CALLER_POOL if self.arch == "arm64" else (X86_CALLER_POOL + (["r11"] if x86_can_use_r11 else [])))
    caller_pool_all = base_caller_pool + [r for r in self.fn_arg_regs if r not in base_caller_pool]
    # On AArch64, v8..v15 are callee-saved (`vecIntact` in Core.lean) and remain untouched;
    # v0..v7 and v16..v29 (22 regs) are caller-saved vector registers (v30, v31 are scratch).
    vec4_pool_all = ([f"v{k}" for k in range(0, 8)] + [f"v{k}" for k in range(16, 30)]
                     if self.arch == "arm64"
                     else [f"xmm{k}" for k in range(1, 15)])
    # Exclude `zmm15` so `u32x4` scratch (`xmm15`) can never clobber a live `u32x16` register.
    vec16_pool_all = [f"zmm{k}" for k in range(16, 31)] + [f"zmm{k}" for k in range(1, 15)]

    # 1. Assign parameters: pass-through params preserved by their crossed callees stay in-place (zero copy/push!);
    # explicit `stack` parameters are stored to dedicated stack slots in the prologue so their entry registers stay free.
    param_regs = set()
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
    # Union of callee clobbers across all calls for picking a safe caller-saved target for copied params
    def _clob_for_crossed(crossed, include_pass_through=True):
        if not crossed:
            return set()
        clob = set()
        for c in crossed:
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
            param_regs.add(cs)
            self.copied_params.append((pname, areg, cs))
            self.var_loc[pname] = ("reg", cs)
            self.var_map.append((pname, f"param ({pty})", cs, f"copied from {areg}"))
            continue
        used_regs.add(areg)
        param_regs.add(areg)
        self.var_loc[pname] = ("reg", areg)
        self.var_map.append((pname, f"param ({pty})", areg, ""))

    if overflow_params:
        pname, areg = overflow_params[0]
        crossed_names = sorted({
            c.name for pn, _ in overflow_params for c in self.var_crossed_calls.get(pn, ())
        })
        c_txt = f" ({', '.join(crossed_names)})" if crossed_names else ""
        p_proof_vars = set(getattr(self, "proof_clause_vars", ()))
        line_no = self.stmts[0].line if self.stmts else 1
        # (a run of bytes copied to the stack could not be indexed there)
        is_bytes = lambda p: getattr(self, "param_types", {}).get(p) == "bytes"
        cold_candidates = [pn for pn, _ in overflow_params if pn not in p_proof_vars and not is_bytes(pn)]
        occ_lines = []
        seen_occ = set()
        for idx_o, (p_occ, _) in enumerate(self.params):
            r_occ = arg_regs[idx_o]
            if not param_needs_copy[p_occ] and self.var_crossed_calls.get(p_occ) and r_occ in all_callee_saved:
                seen_occ.add(p_occ)
                if p_occ in p_proof_vars:
                    tag = " [in proof clause: MUST stay in reg]"
                elif is_bytes(p_occ):
                    tag = " [buffer parameter]"
                else:
                    tag = " [cold param: copy to stack var to free reg]"
                    cold_candidates.append(p_occ)
                occ_lines.append(f"    {p_occ} = {r_occ}{tag}")
        for p_occ, src_r, dst_r in self.copied_params:
            if p_occ in seen_occ:
                continue
            if p_occ in p_proof_vars:
                tag = " [in proof clause: MUST stay in reg]"
            elif is_bytes(p_occ):
                tag = " [buffer parameter]"
            else:
                tag = " [cold param: copy to stack var to free reg]"
                cold_candidates.append(p_occ)
            occ_lines.append(f"    {p_occ} = {dst_r} (from {src_r}){tag}")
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
        lines = [hdr]
        for pn, _ in overflow_params:
            if pn in p_proof_vars:
                lines.append(
                    f"  proof-clause constraint: `{pn}` is named in `maintains`/`writes`/`decreases`/`join`, "
                    f"so `{pn}` MUST stay in a register"
                )
        if occ_lines:
            lines.append("  call-preserved registers already occupied by earlier call-live parameters:")
            lines.extend(occ_lines)
        lines.append("  how to fix:")
        if cold_candidates:
            show_cands = cold_candidates[:len(overflow_params)] if len(overflow_params) > 1 else [cold_candidates[0]]
            for ex_p in show_cands:
                lines.append(
                    f"    - copy a cold parameter (not in proof clauses) into an explicit stack slot before the call: "
                    f"`stack({self.arch}) var saved_{ex_p}: u64 := {ex_p}`"
                )
        elif not is_bytes(pname):
            lines.append(
                f"    - copy a cold parameter into an explicit stack slot before the call: "
                f"`stack({self.arch}) var saved_{pname}: u64 := {pname}`"
            )
        lines.append(("    - or pass" if len(lines) > 1 and lines[-1].startswith("    - ") else "    - pass")
                     + " fewer parameters across the call / split into a smaller helper `fn`")
        scalar_ex = cold_candidates[0] if cold_candidates else (pname if not is_bytes(pname) else None)
        if scalar_ex is not None:
            lines.append(
                f"    - or declare a scalar parameter directly on the stack in the signature: "
                f"`stack({self.arch}) {scalar_ex}: u64`"
            )
        raise HLErr("\n".join(lines))

    # Parameter registers stay in `caller_pool_avail` (except `self_passthrough_regs`, which stay
    # preserved across self-calls) and `callee_pool_all` stays intact, both guarded strictly by `interf`
    # so once a parameter dies, its register is deterministically reclaimed by later locals.
    caller_pool_avail = [r for r in caller_pool_all if r not in self_passthrough_regs]
    self._free_named_scalar_count = 0

    # 2. Local `buf` stack arrays (aligned, reusing dead non-interfering slots)
    off = 0
    buf_slots = []  # [(slot_off, slot_sz, [buf_names])]
    for bname, bsz, balign, _ in self.bufs:
        forb_b = interf.get(bname, set())
        reused = None
        for s_off, s_sz, members in buf_slots:
            if s_sz == bsz and (balign <= 1 or s_off % balign == 0) and all(m not in forb_b for m in members):
                members.append(bname)
                reused = s_off
                break
        if reused is not None:
            self.var_loc[bname] = ("buf", reused)
            self.var_ty[bname] = "buf"
            self.var_map.append((bname, f"buf[{bsz}]", f"[sp+{reused}]", f"align {balign}"))
        else:
            if balign > 1:
                off = (off + balign - 1) // balign * balign
            buf_slots.append((off, bsz, [bname]))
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

    def _pretty_var(v):
        base = re.sub(r"^__inl_\d+_", "", v)
        base = re.sub(r"\$\d+$", "", base)
        return base

    def _est_local_stack(extra_bytes=0, extra_align=1):
        """Estimate local stack usage (callee-saves + bufs + stack vars + alignment/call slot)."""
        cur_off = off
        if extra_bytes > 0:
            cur_off = (cur_off + extra_align - 1) // extra_align * extra_align + extra_bytes
        if self.arch == "x86_64":
            pbytes = 8 * len(self.callee_saved)
            need_a16 = self.uses_zmm or extra_align >= 16 or any(b[2] >= 16 for b in self.bufs)
            rf = (cur_off + 15) // 16 * 16 if (cur_off > 0 and need_a16) else ((cur_off + 7) // 8 * 8 if cur_off > 0 else 0)
            if (rf > 0 or self.has_calls) and need_a16 and ((pbytes + rf + 8) % 16 != 0):
                rf += 8
            return pbytes + rf + (8 if self.has_calls else 0)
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
    param_is_bytes = lambda p: getattr(self, "param_types", {}).get(p) == "bytes"

    def _movable(vnm):
        """A variable in a register that `stack` can be written before: one this function itself declares by
        `let` or `var` (not a parameter, a loop's counter, a local of an `inline fn`, or the value of a call)."""
        if vnm not in declared or vnm in self.param_set or vnm in for_counters:
            return False
        if vnm.startswith(("__inl_", "__call_")):
            return False
        if local_ty[vnm] in ("u32x4", "u32x16"):
            return vnm not in proof_vars and vnm not in loop_mut_pre
        return local_ty[vnm] in ("u64", "u8")

    def _refuse_spill(nm, ty, role, line, eligible_pool, live_pairs, across_call=False):
        disp = _pretty_var(nm)
        disp_tag = " (from inline fn)" if nm.startswith("__inl_") else ""
        slot_sz = 64 if ty == "u32x16" else (16 if ty == "u32x4" else 8)
        what = f"the counter of `for {disp}`" if nm in for_counters else f"`{role} {disp}: {ty}`{disp_tag}"
        lines = [
            f"{self.src}: line {line}: {what} has no free register in fn `{self.fn_name}` on {self.arch} "
            f"(all {len(eligible_pool)} eligible registers are occupied; silent stack spilling is disabled)"
        ]
        if nm.startswith("__call_"):
            lines.append(
                f"  nested-call temporary: `{disp}` holds the return value of a nested call live across another call "
                f"(e.g. `f(g(...), h(...))`); bind the first call's result in a `stack var` before evaluating the second call"
            )
        if across_call:
            callees = sorted({c.name for c in self.var_crossed_calls.get(nm, ())})
            c_txt = f" to {', '.join(callees)}" if callees else ""
            lines.append(
                f"  call-live constraint: `{disp}` is live across call(s){c_txt}, "
                f"so only call-preserved registers ({', '.join(eligible_pool)}) are eligible"
            )
        is_vec = ty in ("u32x4", "u32x16")
        if is_vec and nm in proof_vars:
            lines.append(f"  proof-clause constraint: vector `{disp}` cannot be named as a `stack var` in linear proof clauses")
        elif is_vec and nm in loop_mut_pre:
            lines.append(f"  loop-frame constraint: vector `{disp}` is declared before a runtime loop and written inside it")
        safe_live = []
        safe_param = []
        if live_pairs:
            lines.append("  simultaneously live variables:")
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
                elif is_param and param_is_bytes(vnm):
                    tags.append("buffer parameter")
                elif can_spill_v:
                    if is_param:
                        tags.append("cold param: copy to stack var to free reg")
                        safe_param.append(_pretty_var(vnm))
                    else:
                        tags.append("safe for stack var")
                        safe_live.append((_pretty_var(vnm), vty))
                vdisp = _pretty_var(vnm) + (" (inlined)" if vnm.startswith("__inl_") else "")
                t_str = f" [{'; '.join(tags)}]" if tags else ""
                lines.append(f"    {vdisp} = {vreg}{t_str}")
        cur_stk = _est_local_stack(0, 1)
        next_stk = _est_local_stack(slot_sz, slot_sz)
        delta_stk = next_stk - cur_stk
        can_use_stack = True
        if stack_budget is not None:
            rem_stk = stack_budget - cur_stk
            if rem_stk < delta_stk:
                can_use_stack = False
                lines.append(
                    f"  stack budget constraint: {cur_stk} B already used of explicit `stack {stack_budget}` "
                    f"({max(0, rem_stk)} B remaining after callee-saves/frame overhead; a `{ty}` stack slot needs +{delta_stk} B -> {next_stk} B > {stack_budget} B)"
                )
            else:
                lines.append(
                    f"  stack budget: {cur_stk} B used of explicit `stack {stack_budget}` "
                    f"({rem_stk} B remaining; a `{ty}` stack slot uses +{delta_stk} B -> {next_stk} B)"
                )
        # What to do about it, each with what kind of advice it is: a report that gives the declarations to
        # move (`ode_hl.say_without_a_register`) leaves out the `example`, which names one variable.
        fix = [
            ("narrow", "    - narrow an earlier `let` lifetime (move it closer to use or inside the branch that uses it)"),
            ("split", "    - reuse an existing `var` or split a sub-computation into a private helper `fn` (with its own register pool)"),
        ]
        can_spill_self = ((not is_vec or (nm not in proof_vars and nm not in loop_mut_pre))
                          and not nm.startswith("__inl_") and nm not in for_counters)
        if not can_use_stack:
            fix.append(("no-room",
                f"    - do NOT add another `stack var` here (the fixed `stack {stack_budget}` budget has only {max(0, stack_budget - cur_stk)} B left); "
                f"reduce simultaneously live variables or stage computations sequentially"
            ))
        elif safe_live:
            eg_nm, eg_ty = safe_live[-1]
            fix.append(("example",
                f"    - or move a live local variable to the stack"
                + ("" if eg_ty in ("u32x4", "u32x16") else " (a scalar `stack var` works in loops, across `join`, and in `maintains`)")
                + f": `stack({self.arch}) var {eg_nm}: {eg_ty} := ...`"
            ))
        elif safe_param:
            eg_p = safe_param[0]
            fix.append(("parameter",
                f"    - or copy a parameter to a stack var to free its register: "
                f"`stack({self.arch}) var saved_{eg_p}: u64 := {eg_p}` (then use `saved_{eg_p}`)"
            ))
        elif can_spill_self:
            fix.append(("example",
                f"    - or declare `{disp}` explicitly on the stack: "
                f"`stack({self.arch}) var {disp}: {ty} := ...` (or `stack var {disp}: {ty} := ...`)"
            ))
        else:
            fix.append(("none",
                "    - note: none of the live locals above can become a `stack var`; "
                "factor the call or shorten live ranges across the call"
            ))
        if self.arch == "x86_64" and can_use_stack and (safe_live or safe_param or can_spill_self):
            fix.append(("note",
                f"    - note: `x86_64` has fewer registers for variables ({len(X86_CALLER_POOL) + len(X86_CALLEE_SAVED)} scalars, "
                f"{len(X86_CALLEE_SAVED)} of them kept across any call; {len(vec4_pool_all)} `xmm`) than `arm64` "
                f"({len(ARM_CALLER_POOL) + 1 + len(ARM_CALLEE_SAVED)} scalars, {len(ARM_CALLEE_SAVED)} kept across any call; 22 NEON); "
                "`stack(x86_64) var` frees registers on x86-64 with zero cost on arm64"
            ))
        # The declarations that `stack` can be written before to make room: this one, and those alive with it
        # in a register it could have; the least used first (then the one declared first).
        weight = _use_weights(self.stmts)
        movable = sorted({v for v in [nm] + [v for v, _ in live_pairs] if _movable(v)},
                         key=lambda v: (weight.get(v, 0), declared[v][0]))
        err = HLErr("\n".join(lines + ["  how to fix:"] + [text for _, text in fix]))
        err.no_register = {
            "fn": self.fn_name, "arch": self.arch, "head": lines, "fix": fix,
            "movable": [(_pretty_var(v), declared[v][1], "var" if declared[v][2] else "let") for v in movable],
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
            it[0] not in self.stack_vars and it[1] in ("u64", "u8") and self.var_crossed_calls.get(it[0])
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
            elif ty in ("u64", "u8"):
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

        if ty in ("u64", "u8"):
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
                    f"declare `stack({self.arch}) {role} {nm}: u32x4` so it is preserved across the call"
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
                    f"declare `stack({self.arch}) {role} {nm}: u32x16` so it is preserved across the call"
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

    # 4. Exact stack frame layout & alignment
    stack_var_bytes_total = max(0, off - buf_bytes_total)
    if self.arch == "x86_64":
        push_bytes = 8 * len(self.callee_saved)
        need_align16 = self.uses_zmm or any(b[2] >= 16 for b in self.bufs)
        raw_frame = (off + 15) // 16 * 16 if (off > 0 and need_align16) else ((off + 7) // 8 * 8 if off > 0 else 0)
        # System V entry pushes an 8-byte return address (`rsp % 16 == 8`): pad `raw_frame`
        # by 8 bytes whenever 16-byte stack alignment is needed (both calls and leaf SIMD/bufs)
        # so `rsp % 16 == 0` and 16B/64B stack accesses never straddle a 64B cache line.
        if raw_frame > 0 and need_align16 and ((push_bytes + raw_frame + 8) % 16 != 0):
            raw_frame += 8
        elif self.has_calls and need_align16 and ((push_bytes + raw_frame + 8) % 16 != 0):
            raw_frame += 8
        self.frame_bytes = raw_frame
        call_slot_bytes = 8 if self.has_calls else 0
        self.total_stack = push_bytes + raw_frame + call_slot_bytes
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



def _compute_clobbered_regs(asm_lines, arch, callee_saved, callee_clobbers, self_name=None, self_preserved=()):
    """Return exact set of GPRs modified (and not restored) by `asm_lines`."""
    ret_reg = "x0" if arch == "arm64" else "rax"
    clob = {ret_reg}
    saved = set(callee_saved)
    self_pres = set(self_preserved)
    reg_set = (set(ARM_ARGS + ARM_SCRATCH + ARM_CALLER_POOL + ARM_CALLEE_SAVED)
               if arch == "arm64"
               else set(X86_ARGS + X86_SCRATCH + X86_CALLER_POOL + X86_CALLEE_SAVED))
    r32_to_64 = {v: k for k, v in X86_REG32.items()}
    r8_to_64 = {v: k for k, v in X86_REG8.items()}
    in_place = False
    for raw in asm_lines:
        s = raw.strip()
        if s in ("place {", "check {"):
            in_place = True; continue
        if in_place:
            if s == "}": in_place = False
            continue
        if not s or s.startswith("@") or s in ("wrap", "ret", "vzeroupper"):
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
    """Build an Ode `calling { in ... [out = ...] preserves ... }` block advertising every preserved GPR
    (and custom `in` registers for private helpers with >6 x86_64 or >8 arm64 parameters)."""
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
        lines.append(f"    in {in_parts}")
    if has_return:
        lines.append(f"    out = {ret_reg}")
    lines.append(f"    preserves {', '.join(pres) if pres else 'none'}")
    lines.append("}")
    return "\n".join(lines)


