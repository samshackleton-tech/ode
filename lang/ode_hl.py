#!/usr/bin/env python3
"""High-Level Ode: Minimal Wirth-Style Structured Language and Deterministic 1-to-1 Lowering.

Organized into five small phase modules (re-exported here for backwards compatibility):
  - `hl_ast.py`    : AST, constant folding, target tables
  - `ode2_proto.py` : compile-time `inline fn`, `proto`/`mixin`/`fix`, and `unroll` expansion
  - `hl_place.py`  : spec-fact extraction, `place` helpers, post-lowering invariant verifier
  - `hl_alloc.py`  : liveness, interference, deterministic graph-coloring allocator, calling conv
  - `ode_hl.py`    : `HLLower` deterministic 1-to-1 x86-64/arm64 codegen and public entry points

This compiler is relied on for nothing in Bob's reliance set: it outputs ordinary ELF machine code
and proof hints, and Bob verifies only the compiled `.o` bytes via `odeverify` or `ode-verify2`.
"""
import contextlib
import os
import re
import sys

_KCHECK_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "kcheck")
if _KCHECK_DIR not in sys.path:
    sys.path.insert(0, _KCHECK_DIR)
import ode as _ode_spec  # noqa: E402

from hl_ast import *  # noqa: F401,F403
from hl_ast import (
    _INTRINSICS, _VEC4_INTRINSICS, _VEC16_INTRINSICS, _IN_PLACE_VEC4, _arm_w,
    _replace_reg_var_expr, _const_eval_binop, _const_eval_cond, _is_on_stack,
    _alpha_rename_blocks, _fold_const_lets, _mutated_vars, _written_vars,
    _written_bufs, _first_self_call_line, _used_vars_expr, _collect_real_calls_expr,
    _expr_is_tail_call, _stmts_always_exit, _expr_brief, _clobber_sensitive_vars,
    _calls_a_fn, _SPEC_VAR, _subst_spec_var,
)
from hl_place import *  # noqa: F401,F403
from hl_place import (
    _negate_cond, _extract_conjuncts, _pure_to_spec, _linear_to_spec, _cmp_to_fact,
    HLInvariantError, verify_lowered_invariants, _vec_alias_key,
)
from hl_alloc import (
    _analyze_calls_and_vars, compute_interference, allocate_vars,
    tail_call_eligible, _compute_clobbered_regs, _build_auto_calling,
)


# ---------------------------------------------------------------------------
# Deterministic Lowering Engine (`HLLower`)
# ---------------------------------------------------------------------------

def _check_no_nested_calls(stmts, fn_names, src):
    """Refuse nested function calls inside compound expressions (Ode 2.0 §4: no silent multi-call
    hoisting — bind each call result explicitly with `let t = f(...)`)."""
    def _chk_arg(e, ctx):
        calls = _collect_real_calls_expr(e, fn_names)
        if calls:
            lbl = "function call" if isinstance(e, Call) and _calls_a_fn(e.name, fn_names) else "nested function call"
            raise HLErr(
                f"{src}: line {getattr(e, 'line', 1)}: {lbl} inside {ctx} is not allowed; "
                f"bind each call result sequentially, starting with `let t = {calls[0].name}(...)`"
            )

    def _chk_rhs(e):
        if e is None:
            return
        if isinstance(e, Call) and _calls_a_fn(e.name, fn_names):
            for a in e.args:
                _chk_arg(a, f"argument of `{e.name}(...)`")
            return
        _chk_arg(e, "compound expression")

    for st in stmts:
        if isinstance(st, (LetStmt, AssignStmt, ExprStmt, ReturnStmt)):
            _chk_rhs(st.expr)
        elif isinstance(st, StoreStmt):
            _chk_arg(st.idx, "store index")
            _chk_arg(st.expr, "store value")
        elif isinstance(st, IfStmt):
            _chk_arg(st.cond, "`if` condition")
            _check_no_nested_calls(st.then_body, fn_names, src)
            _check_no_nested_calls(st.else_body, fn_names, src)
        elif isinstance(st, (WhileStmt, ForStmt)):
            if isinstance(st, WhileStmt):
                _chk_arg(st.cond, "`while` condition")
            _check_no_nested_calls(st.body, fn_names, src)
        elif isinstance(st, BlockStmt):
            _check_no_nested_calls(st.body, fn_names, src)


def _fmt_write_clause(w):
    if isinstance(w, (tuple, list)) and len(w) >= 4:
        if w[1] == "suffix":
            return f"{w[0]}[{w[2]}..] == {w[3]}[{w[2]}..]"
        if w[1] == "prefix":
            return f"{w[0]}[0..{w[2]}] == {w[3]}[0..{w[2]}]"
    return str(w)


class HLLower:
    def __init__(self, fn_name, params, arch, stmts, src, fn_names=None, explicit_stack=False, callee_clobbers=None, needs=(), hl_inlines=None, writable_bufs=(), allow_private_args=False, callee_arg_regs=None, callee_param_names=None, callee_ret_specs=None, stack_budget=None, param_storage=None, allow_x86_r11=True, fn_line=1, file_consts=None, spec_def_names=None, extra_preserves=(), has_return=True):
        self.fn_name = fn_name
        self.fn_line = int(fn_line or 1)
        self.extra_preserves = tuple(extra_preserves or ())
        self.has_return = bool(has_return)
        self.params = params          # [(name, kind_str)]
        self.param_names = [p[0] for p in params]
        self.param_set = set(self.param_names)
        self.param_storage = dict(param_storage) if param_storage else {}
        self.arch = arch              # "x86_64" or "arm64"
        self.src = src
        self.allow_x86_r11 = bool(allow_x86_r11)
        self.fn_names = set(fn_names) if fn_names is not None else None
        self.spec_def_names = dict(spec_def_names) if isinstance(spec_def_names, dict) else ({n: n for n in spec_def_names} if spec_def_names else {})
        self.explicit_stack = explicit_stack
        self.stack_budget = stack_budget
        self.callee_clobbers = dict(callee_clobbers) if callee_clobbers else {}
        self.allow_private_args = bool(allow_private_args)
        self.callee_arg_regs = dict(callee_arg_regs) if callee_arg_regs else {}
        self.callee_param_names = dict(callee_param_names) if callee_param_names else {}
        self.callee_ret_specs = dict(callee_ret_specs) if callee_ret_specs else {}
        self.needs = set(needs) if needs else set()
        self.hl_inlines = dict(hl_inlines) if hl_inlines else {}

        stmts = fold_branches(stmts, src)
        _check_no_nested_calls(stmts, self.fn_names, src)
        self.stmts = _alpha_rename_blocks(stmts, self.param_names)
        init_consts = (
            {k: v for k, v in file_consts.items() if k not in self.param_set}
            if file_consts else None
        )
        self.stmts, self.const_vals = _fold_const_lets(self.stmts, arch=self.arch, init_consts=init_consts)
        self._check_loop_guards()
        self._auto_carried_writes = self._carry_unmodified_writes()
        self.proof_clause_vars, self.loop_mutated_pre_vars = self._collect_storage_constraints()
        self._live_temps = {}  # reg -> description of held temporary value
        self._alloc_scratch_regs = set()  # x86-64 scratch regs (`r11`/`r10`) allocated to variables
        self._free_caller_regs = []       # unused caller-saved GPRs available as overflow expression scratch
        self._vec_scratch_held = set()  # live vector scratch registers (never silently clobbered)
        self.fn_written_vars = _written_vars(self.stmts)
        self.fn_mutated_vars = _mutated_vars(self.stmts)
        (self.locals_order, self.local_types, self.stack_vars, self.bufs,
         self.has_calls, self.live_across_call, self.var_crossed_calls, decl_stack_params) = _analyze_calls_and_vars(
            self.stmts, self.param_names, self.fn_names, self_name=fn_name, arch=self.arch,
            written_vars=self.fn_written_vars, src=self.src,
        )
        # Param types (`u8` vs `u64` / `bytes`) and read-only `bytes` params (`n bytes` and `N bytes`).
        # `N u32` parameters are 4-byte-aligned word-modeled buffer pointers.
        written_bufs = _written_bufs(self.stmts) | set(writable_bufs)
        self.written_bufs = written_bufs
        self.param_types = {}
        self.ro_dyn_bytes = set()
        for pname, pty in params:
            t = pty.strip()
            if "bytes" in t:
                self.param_types[pname] = "bytes"
                m_len = re.match(r"^([A-Za-z0-9_]+)\s+bytes$", t)
                if m_len and pname not in written_bufs:
                    self.ro_dyn_bytes.add(pname)
            elif re.fullmatch(r"\d+\s+u32", t):
                self.param_types[pname] = "bytes"
            elif t in ("u8", "u32"):
                self.param_types[pname] = t
            else:
                self.param_types[pname] = "u64"
        self.stack_params = set(decl_stack_params)
        for pname, _ in params:
            st_spec = self.param_storage.get(pname, False)
            if st_spec and _is_on_stack(st_spec, self.arch):
                self.stack_params.add(pname)
        self.self_call_line = _first_self_call_line(self.stmts, self.fn_name)

        self.var_loc = {}        # name -> ("reg", reg) | ("spill", sp_offset) | ("buf", sp_offset)
        self.var_ty = {}         # name -> "u64" | "u8" | "u32x4" | "u32x16" | "bytes" | "buf"
        self.copied_params = []  # [(pname, entry_reg, saved_reg)]
        self.stack_param_spills = []  # [(pname, entry_reg)]
        self.callee_saved = []   # list of callee-saved regs used
        self.uses_zmm = False
        self.frame_bytes = 0     # local buffer + spill bytes (excluding saved regs)
        self.total_stack = 0     # exact stack budget for contract
        self.var_map = []        # [(name, role, loc_str, note)] for `ode advise --asm`

        try:
            allocate_vars(self)
        except HLErr as exc:
            if getattr(exc, "no_register", None) and self._auto_carried_writes:
                # Carrying `writes` across a later read-only loop or `join` exceeded the register budget:
                # strip the auto-carried clauses and retry with the user-written clauses only.
                for st_obj, n_added in self._auto_carried_writes:
                    if isinstance(st_obj, JoinStmt):
                        st_obj._carried_writes = []
                        st_obj._carried_facts = []
                    else:
                        del st_obj.writes[-n_added:]
                self._auto_carried_writes = []
                self.proof_clause_vars, self.loop_mutated_pre_vars = self._collect_storage_constraints()
                (self.locals_order, self.local_types, self.stack_vars, self.bufs,
                 self.has_calls, self.live_across_call, self.var_crossed_calls, _dsp2) = _analyze_calls_and_vars(
                    self.stmts, self.param_names, self.fn_names, self_name=fn_name, arch=self.arch,
                    written_vars=self.fn_written_vars, src=self.src,
                )
                self.stack_params |= _dsp2
                self.var_loc, self.var_ty, self.copied_params, self.stack_param_spills, self.callee_saved, self.var_map = {}, {}, [], [], [], []
                self.uses_zmm, self.frame_bytes, self.total_stack = False, 0, 0
                allocate_vars(self)
            else:
                raise

        # Prefer temporaries that have no name anywhere. A named register
        # can also serve when both its vector views are free at this step.
        named = {_vec_alias_key(r) for kind, r in self.var_loc.values() if kind == 'reg'}
        def order(*regs):
            return tuple(sorted(regs, key=lambda r: _vec_alias_key(r) in named))
        self._vec_scratch16 = order('zmm0', 'zmm31')
        self._vec_scratch4 = ('v31', 'v30') if arch == 'arm64' else order('xmm0', 'xmm15')
        self._vec_temps = set()
        self._vec_site = None
        self.out_lines = []      # [(src_line, text)]
        self._last_place = None  # active place at current instruction offset (dict or None)
        self.lbl_seq = 0
        self.loop_stack = []     # [(head_lbl, end_lbl, step_lbl_or_None)]
        self.loop_writes = []    # stack of active enclosing loop `writes` clauses (forwarded to inner `join`s)
        self.loops_meta = []     # metadata for each runtime `while`/`for` loop (used by source diagnostics)
        self.joins_meta = []     # metadata for each `join` merge point (used by source diagnostics)
        self.place_at = {}       # lowered line index -> nearest enclosing loop or join in this block
        self.active_place = None
        self.active_facts = []   # [(fact_str, vars_used)]
        self.pure_aliases = {}   # immutable `let` var -> (spec_expr_str, vars_used)
        self.defined_vars = set(self.param_names)
        self.reg_owner = {self.var_loc[p][1]: p for p in self.param_names if self.var_loc[p][0] == "reg"}
        self.slot_owner = {
            self.var_loc[p][1]: p for p in self.param_names
            if self.var_loc[p][0] == "spill" and self.param_types.get(p) != "bytes"
        }

    def _stack_entry_off(self, sp_off):
        """Return the entry-relative signed stack offset (`entry_rsp + off`) for `[sp + sp_off]`."""
        if self.arch == "x86_64":
            return sp_off - (8 * len(self.callee_saved) + self.frame_bytes)
        return sp_off - self.frame_bytes

    def _place_name(self, name):
        # A proof can refer to both the entry parameter `x8` and the
        # current occupant of register x8. Give the latter a distinct name.
        while name in self.param_set:
            name = '_' + name
        return name

    def _slot_sym(self, var_name):
        """The name a place gives the stack slot of `var_name`. No two variables get one name: a variable
        declared again is `NAME$N` here (`hl_ast`), `$` is no letter of a place's names, and to write it
        `_` would give `q$1` the name of a variable `q_1`."""
        base, _, again = var_name.partition("$")
        sym = f"ode_r{again}_{base}" if again else f"ode_s_{base}"
        assert re.fullmatch(r"\w+", sym), var_name
        return self._place_name(sym)

    def _carry_unmodified_writes(self):
        """Carry a completed loop's `writes out[.. expr] = rhs` across a subsequent
        sibling `join` that does not write `out` and does not mutate any variable in
        that `writes` clause. Read-only loops preserve prior `wrote`/`range` natively
        in the verifier (`p.wrote.isNone`) without synthetic `writes` or extra regs."""
        added = []

        def _spec_idents(expr_s):
            if not expr_s:
                return set()
            return set(re.findall(r"\b[A-Za-z_]\w*(?:\$\d+)?\b", str(expr_s)))

        def _stmts_write_buf(sts, bname):
            if bname in _written_bufs(sts):
                return True
            for st in sts:
                exprs = ([st.expr] if isinstance(st, (LetStmt, AssignStmt, ExprStmt, ReturnStmt)) and st.expr is not None
                         else ([st.idx, st.expr] if isinstance(st, StoreStmt) else []))
                for expr in exprs:
                    for c in _collect_real_calls_expr(expr, self.fn_names):
                        if any(bname in _used_vars_expr(ae) for ae in c.args):
                            return True
                if isinstance(st, IfStmt):
                    if _stmts_write_buf(st.then_body, bname) or _stmts_write_buf(st.else_body, bname):
                        return True
                elif isinstance(st, (WhileStmt, ForStmt, BlockStmt)):
                    if _stmts_write_buf(st.body, bname):
                        return True
            return False

        def walk_seq(sts, active):
            cur = dict(active)
            for st in sts:
                if isinstance(st, (WhileStmt, ForStmt)):
                    wvars = _written_vars(st.body) | ({st.var} if isinstance(st, ForStmt) else set())
                    own_bufs = {w[0] for w in st.writes}
                    for wb, (_, nvars, _) in list(cur.items()):
                        if wb in own_bufs or _stmts_write_buf(st.body, wb) or (nvars & wvars):
                            cur.pop(wb, None)
                    walk_seq(st.body, {})
                    exit_facts = []
                    if isinstance(st, ForStmt) and st.step == 1 and not self._has_direct_break(st.body):
                        hi_lin = _linear_to_spec(st.hi)
                        if hi_lin is not None and not (hi_lin[1] & wvars):
                            exit_facts.append((f"{st.var} == {hi_lin[0]}", {st.var} | hi_lin[1]))
                    for w in st.writes:
                        wb, _, wis, wrhs = w
                        nvars = (_spec_idents(wis) | _spec_idents(wrhs)) - {wb}
                        cur[wb] = (w, nvars, exit_facts)
                elif isinstance(st, JoinStmt):
                    # A place has one range. An explicit assertion always wins.
                    if not st.writes and len(cur) == 1:
                        st._carried_writes = [wclause for wclause, _, _ in cur.values()]
                        cf = []
                        for _, _, ef in cur.values():
                            for fs, _ in ef:
                                if fs not in cf:
                                    cf.append(fs)
                        st._carried_facts = cf
                        added.append((st, len(st._carried_writes)))
                elif isinstance(st, IfStmt):
                    wvars = _written_vars([st])
                    for wb, (_, nvars, ef) in list(cur.items()):
                        ef_v = set().union(*(fv for _, fv in ef)) if ef else set()
                        if _stmts_write_buf([st], wb) or ((nvars | ef_v) & wvars):
                            cur.pop(wb, None)
                    walk_seq(st.then_body, cur)
                    walk_seq(st.else_body, cur)
                elif isinstance(st, BlockStmt):
                    cur = walk_seq(st.body, cur)
                else:
                    wvars = _written_vars([st])
                    for wb, (_, nvars, ef) in list(cur.items()):
                        ef_v = set().union(*(fv for _, fv in ef)) if ef else set()
                        if _stmts_write_buf([st], wb) or ((nvars | ef_v) & wvars):
                            cur.pop(wb, None)
            return cur

        walk_seq(self.stmts, {})
        return added

    def _collect_storage_constraints(self):
        """Collect (1) vector variables referenced in proof clauses and (2) pre-loop variables written
        inside a runtime loop (scalar `stack var`s are supported across loops, joins, and proof clauses)."""
        proof_vars = set()
        loop_mut_pre = set()

        def add_spec(s):
            if s:
                proof_vars.update(re.findall(r"\b[A-Za-z_]\w*(?:\$\d+)?\b", str(s)))

        def walk(sts, pre_decls):
            cur = set(pre_decls)
            for st in sts:
                if isinstance(st, LetStmt):
                    cur.add(st.name)
                elif isinstance(st, JoinStmt):
                    for f in st.facts:
                        add_spec(f)
                    for w in st.writes or getattr(st, "_carried_writes", ()):
                        for x in w:
                            add_spec(x)
                elif isinstance(st, CheckStmt):
                    for f in st.facts:
                        add_spec(f)
                elif isinstance(st, (WhileStmt, ForStmt)):
                    for m in st.maintains:
                        add_spec(m)
                    for w in st.writes:
                        if isinstance(w, (tuple, list)):
                            for x in w:
                                add_spec(x)
                        else:
                            add_spec(w)
                    add_spec(st.decreases)
                    if isinstance(st, ForStmt):
                        proof_vars.add(st.var)
                    w_body = _written_vars(st.body)
                    loop_mut_pre.update(cur & w_body)
                    inner = set(cur)
                    if isinstance(st, ForStmt):
                        inner.add(st.var)
                    walk(st.body, inner)
                elif isinstance(st, IfStmt):
                    walk(st.then_body, cur)
                    walk(st.else_body, cur)
                elif isinstance(st, BlockStmt):
                    walk(st.body, cur)

        walk(self.stmts, set(self.param_names))
        return proof_vars, loop_mut_pre

    def _check_loop_guards(self):
        """Catch loop constructs that `Core.lean` refuses at compile time with clear guidance:
        1. `for`/`while` loop without `unroll` in a function with a `counter` parameter.
        2. `join maintains` placed after updating the loop's `decreases` variable."""
        has_counter = any(pty.strip() == "counter" for _, pty in self.params)

        def walk(sts):
            for st in sts:
                if isinstance(st, (WhileStmt, ForStmt)):
                    if has_counter:
                        kind = "for" if isinstance(st, ForStmt) else "while"
                        raise HLErr(
                            f"{self.src}: line {st.line}: `{kind}` loop without `unroll` in function `{self.fn_name}` "
                            f"with a `counter` parameter is not supported (use `unroll` on fixed-bound loops, "
                            f"e.g. `unroll i in 0..N`)"
                        )
                    body_written = _written_vars(st.body)
                    if isinstance(st, WhileStmt) and st.decreases:
                        dec_vars = set(re.findall(r"\b[A-Za-z_]\w*(?:\$\d+)?\b", st.decreases)) & body_written
                        if dec_vars:
                            seen_dec_write = False
                            for bidx, bst in enumerate(st.body):
                                if isinstance(bst, JoinStmt) and seen_dec_write:
                                    tail_written = _written_vars(st.body[bidx + 1:])
                                    if not (dec_vars & tail_written):
                                        dv = sorted(dec_vars)[0]
                                        dec_s = st.decreases.strip()
                                        raise HLErr(
                                            f"{self.src}: line {bst.line}: `join invariant` appears after updating loop "
                                            f"`decreases` variable `{dv}` (measure `{dec_s}`), which discards the relation "
                                            f"needed to show `{dec_s}` strictly decreased at the `while` back-edge; "
                                            f"join before updating `{dv}`, or update `{dv}` after `join invariant`"
                                        )
                                if _written_vars([bst]) & dec_vars:
                                    seen_dec_write = True
                    walk(st.body)
                elif isinstance(st, IfStmt):
                    walk(st.then_body)
                    walk(st.else_body)
                elif isinstance(st, BlockStmt):
                    walk(st.body)

        walk(self.stmts)

    def emit(self, line, text):
        s = text.strip()
        if s and not s.startswith("@") and s != "wrap":
            self._last_place = None
            if self.active_place is not None:
                self.place_at[len(self.out_lines)] = self.active_place
        self.out_lines.append((line, text))

    def fresh_label(self, prefix):
        self.lbl_seq += 1
        return f"@{prefix}_{self.lbl_seq}"

    def _scratch_pool(self):
        if self.arch == "arm64":
            base = list(ARM_SCRATCH)
        elif not self._alloc_scratch_regs:
            base = list(X86_SCRATCH)
        else:
            base = [r for r in X86_SCRATCH if r not in self._alloc_scratch_regs]
        if self._free_caller_regs:
            for r in self._free_caller_regs:
                if r not in base:
                    base.append(r)
        return base

    @contextlib.contextmanager
    def _temp_reg(self, line=0, avoid=(), why="intermediate value"):
        """Wirth scratch-register stack: allocate one free scratch GPR and release it on exit,
        or fail immediately with a live-register snapshot asking the cOder to bind a `let`."""
        pool = self._scratch_pool()
        r = next((cand for cand in pool if cand not in self._live_temps and cand not in avoid), None)
        if r is None:
            lines = [
                f"{self.src}: line {line}: expression needs another temporary register on {self.arch} "
                f"(fixed scratch pool: {', '.join(pool)})"
            ]
            if self._live_temps:
                lines.append("  currently held scratch registers:")
                for treg in pool:
                    if treg in self._live_temps:
                        lines.append(f"    {treg} holds: {self._live_temps[treg]}")
            if avoid:
                lines.append(f"  reserved for output/operand: {', '.join(avoid)}")
            lines.append(f"  needed for: {why}")
            lines.append(f"  unused named scalar registers in fn `{self.fn_name}`: {self._free_named_scalar_count}")
            if self._free_named_scalar_count > 0:
                lines.append(f"  fix: bind one subexpression with `let tmp = ...` before line {line}.")
            else:
                lines.append(f"  fix: bind one subexpression with `frame({self.arch}) let tmp = ...` or shorten an earlier live range before line {line}.")
            raise HLErr("\n".join(lines))
        self._live_temps[r] = why
        try:
            yield r
        finally:
            self._live_temps.pop(r, None)

    @contextlib.contextmanager
    def _protect(self, reg, why="held operand"):
        """Hold `reg` in `_live_temps` while nested subexpressions run if `reg` belongs to the scratch pool."""
        added = reg in self._scratch_pool() and reg not in self._live_temps
        if added:
            self._live_temps[reg] = why
        try:
            yield reg
        finally:
            if added:
                self._live_temps.pop(reg, None)

    @contextlib.contextmanager
    def _hold_expr(self, e, avoid=(), why=None):
        """Yield a register holding scalar expr `e` (zero-copy if already in a named reg not in `avoid`),
        protected in `_live_temps` until the `with` block exits."""
        desc = why or f"`{_expr_brief(e)}`"
        if isinstance(e, RawReg) and e.reg not in avoid:
            with self._protect(e.reg, why=desc):
                yield e.reg
            return
        if isinstance(e, Var) and e.name in self.var_loc and self.var_loc[e.name][0] == "reg":
            vr = self.var_loc[e.name][1]
            if vr not in avoid:
                yield vr
                return
        with self._temp_reg(getattr(e, "line", 0), avoid=avoid, why=desc) as tr:
            self._eval_scalar(e, tr)
            yield tr

    @staticmethod
    def _has_direct_break(sts):
        for st in sts:
            if isinstance(st, BreakStmt):
                return True
            if isinstance(st, IfStmt) and (
                HLLower._has_direct_break(st.then_body) or HLLower._has_direct_break(st.else_body)
            ):
                return True
            if isinstance(st, BlockStmt) and HLLower._has_direct_break(st.body):
                return True
        return False

    def _expr_reads_reg(self, e, reg):
        """True if scalar expression `e` reads any variable or buffer base currently located in `reg`."""
        if isinstance(e, Var):
            return self.var_loc.get(e.name) == ("reg", reg)
        if isinstance(e, RawReg):
            return e.reg == reg
        if isinstance(e, IndexLoad):
            if (e.buf.reg == reg) if isinstance(e.buf, RawReg) else (self.var_loc.get(e.buf) == ("reg", reg)):
                return True
        return any(self._expr_reads_reg(ch, reg) for ch in expr_children(e))

    def _emit_prologue(self, line):
        if self.arch == "x86_64":
            for r in self.callee_saved:
                self.emit(line, f"push {r}")
            if self.frame_bytes > 0:
                self.emit(line, f"sub rsp, {self.frame_bytes}")
            for pname, areg in self.stack_param_spills:
                sp_off = self.var_loc[pname][1]
                if not (0 <= sp_off < (1 << 31)):
                    raise HLErr(f"{self.src}: line {line}: stack slot offset {sp_off} for `{pname}` out of signed 32-bit range")
                self.emit(line, f"mov qword ptr [rsp + {sp_off}], {areg}")
            for _, areg, cs in self.copied_params:
                self.emit(line, f"mov {cs}, {areg}")
        else:
            if self.frame_bytes > 4095:
                raise HLErr(
                    f"{self.src}: line {line}: `fn {self.fn_name}` local stack frame is {self.frame_bytes} bytes, "
                    f"exceeding AArch64's 4095-byte immediate limit for `sub sp, sp, #imm12` "
                    f"(split local `buf`s across helper `fn`s so each function's own frame stays <= 4080 bytes)"
                )
            if self.frame_bytes > 0:
                self.emit(line, f"sub sp, sp, {self.frame_bytes}")
            slot = 0
            if self.has_calls:
                self.emit(line, f"str x30, [sp, {slot}]")
                slot += 8
            for r in self.callee_saved:
                self.emit(line, f"str {r}, [sp, {slot}]")
                slot += 8
            for pname, areg in self.stack_param_spills:
                sp_off = self.var_loc[pname][1]
                if not (0 <= sp_off <= 32760 and sp_off % 8 == 0):
                    raise HLErr(f"{self.src}: line {line}: AArch64 stack slot offset {sp_off} for `{pname}` exceeds 32760 or is not 8-byte aligned")
                self.emit(line, f"str {areg}, [sp, {sp_off}]")
            for _, areg, cs in self.copied_params:
                self.emit(line, f"mov {cs}, {areg}")

    def _emit_epilogue(self, line):
        if self.arch == "x86_64":
            if self.uses_zmm:
                self.emit(line, "vzeroupper")
            if self.frame_bytes > 0:
                self.emit(line, f"add rsp, {self.frame_bytes}")
            for r in reversed(self.callee_saved):
                self.emit(line, f"pop {r}")
        else:
            if self.frame_bytes > 0:
                slot = 0
                if self.has_calls:
                    self.emit(line, f"ldr x30, [sp, {slot}]")
                    slot += 8
                for r in self.callee_saved:
                    self.emit(line, f"ldr {r}, [sp, {slot}]")
                    slot += 8
                self.emit(line, f"add sp, sp, {self.frame_bytes}")

    def _emit_imm(self, line, dst, val):
        x = val & ((1 << 64) - 1)
        if self.arch == "x86_64":
            self.emit(line, f"mov {dst}, {x}")
        else:
            self.emit(line, f"mov {dst}, {x & 0xFFFF}")
            for shift in (16, 32, 48):
                chunk = (x >> shift) & 0xFFFF
                if chunk:
                    self.emit(line, f"movk {dst}, {chunk}, lsl {shift}")

    def _load_var(self, line, name, dst):
        if name not in self.var_loc:
            raise HLErr(f"{self.src}: line {line}: unknown variable `{name}`")
        kind, val = self.var_loc[name]
        if kind == "reg":
            if val != dst:
                ty = self.var_ty[name]
                if ty in ("u32x4", "u32x16"):
                    if not (dst.startswith(("xmm", "zmm", "v"))):
                        raise HLErr(
                            f"{self.src}: line {line}: vector variable `{name}` (type `{ty}`) cannot be loaded "
                            f"into scalar register `{dst}`"
                        )
                if ty == "u32x4":
                    if self.arch == "x86_64":
                        self.emit(line, f"vmovdqa {dst}, {val}")
                    else:
                        self.emit(line, f"orr {dst}.16b, {val}.16b, {val}.16b")
                elif ty == "u32x16":
                    self.emit(line, f"vmovdqa32 {dst}, {val}")
                else:
                    self.emit(line, f"mov {dst}, {val}")
            return dst
        if kind == "buf":
            if self.arch == "x86_64":
                self.emit(line, f"lea {dst}, [rsp + {val}]")
            else:
                self.emit(line, f"add {dst}, sp, {val}")
            return dst
        # spill
        ty = self.var_ty[name]
        if ty == "u32x4":
            if self.arch == "x86_64":
                self.emit(line, f"vmovdqu {dst}, [rsp + {val}]")
            else:
                self.emit(line, f"ldr q{dst[1:]}, [sp, {val}]")
        elif ty == "u32x16":
            self.emit(line, f"vmovdqu32 {dst}, [rsp + {val}]")
        else:
            if self.arch == "x86_64":
                self.emit(line, f"mov {dst}, qword ptr [rsp + {val}]")
            else:
                self.emit(line, f"ldr {dst}, [sp, {val}]")
        return dst

    def _store_var(self, line, name, src_reg):
        kind, val = self.var_loc[name]
        ty = self.var_ty[name]
        if kind == "reg":
            if src_reg != val:
                if ty == "u32x4":
                    if self.arch == "x86_64":
                        self.emit(line, f"vmovdqa {val}, {src_reg}")
                    else:
                        self.emit(line, f"orr {val}.16b, {src_reg}.16b, {src_reg}.16b")
                elif ty == "u32x16":
                    self.emit(line, f"vmovdqa32 {val}, {src_reg}")
                else:
                    self.emit(line, f"mov {val}, {src_reg}")
            return
        if ty == "u32x4":
            if self.arch == "x86_64":
                self.emit(line, f"vmovdqu [rsp + {val}], {src_reg}")
            else:
                self.emit(line, f"str q{src_reg[1:]}, [sp, {val}]")
        elif ty == "u32x16":
            self.emit(line, f"vmovdqu32 [rsp + {val}], {src_reg}")
        else:
            if self.arch == "x86_64":
                self.emit(line, f"mov qword ptr [rsp + {val}], {src_reg}")
            else:
                self.emit(line, f"str {src_reg}, [sp, {val}]")

    @contextlib.contextmanager
    def _emit_addr_held(self, line, buf_name, idx_e, avoid=(), reuse_dst=None, allow_sp=True, align_req=1):
        """Compute `(base_reg, const_offset)` for `buf[idx_e]`, protecting any allocated scratch `base_reg`.
        If `reuse_dst` is a scratch register allocated for the enclosing load (not read by `buf`/`idx_e`),
        evaluate `idx_e` directly into `reuse_dst` so an empty output register is never wasted.
        On `arm64`, `allow_sp=False` materializes `add r, sp, disp` because `arm64.tab` only has
        `[sp, N]` forms for 64-bit (`ldr`/`str`) and 128-bit (`ldr q`/`str q`), not `w` or byte loads/stores;
        `align_req` ensures immediate displacements on `arm64` are multiples of 4/8/16 (materializing
        `add tmp, base, disp` with offset 0 whenever `disp % align_req != 0` or `disp < 0`)."""
        def _fold_const(ex):
            if isinstance(ex, BinOp):
                l, r = _fold_const(ex.left), _fold_const(ex.right)
                if isinstance(l, Num) and isinstance(r, Num):
                    v = _const_eval_binop(ex.op, l.val, r.val)
                    if v is not None and 0 <= v < (1 << 64):
                        return Num(v, ex.line)
                return BinOp(ex.op, l, r, ex.line)
            return ex
        idx_e = _fold_const(idx_e)
        if isinstance(buf_name, RawReg):
            bkind, bval, bty = "reg", buf_name.reg, "u64"
            buf_label = buf_name.reg
        else:
            if buf_name not in self.var_loc:
                raise HLErr(f"{self.src}: line {line}: unknown buffer `{buf_name}`")
            bkind, bval = self.var_loc[buf_name]
            bty = self.var_ty.get(buf_name)
            buf_label = buf_name
        if bkind != "buf":
            if bty in ("u32x4", "u32x16"):
                sz = 64 if bty == "u32x16" else 16
                raise HLErr(
                    f"{self.src}: line {line}: cannot index `{bty}` variable `{buf_label}` as a memory buffer; "
                    f"declare `buf {buf_label}: {sz} bytes align {sz}` to load/store sub-vectors via `.u32x4(off)` / `.u32x16(off)`"
                )
            if bkind == "spill" and bty != "bytes":
                raise HLErr(
                    f"{self.src}: line {line}: cannot index `stack var` `{buf_label}` directly as a pointer; "
                    f"keep buffer pointers in registers or copy into a register (`let p: u64 := {buf_label}`) before indexing"
                )
        addr_why = f"address of `{buf_label}[{_expr_brief(idx_e)}]`"
        can_reuse = (
            reuse_dst is not None
            and reuse_dst in self._scratch_pool()
            and reuse_dst not in avoid
            and (bkind != "reg" or bval != reuse_dst)
            and not self._expr_reads_reg(idx_e, reuse_dst)
        )
        def _x86_disp32_ok(d):
            return -(1 << 31) <= d < (1 << 31)
        def _arm_needs_mat(d):
            return self.arch == "arm64" and d != 0 and (d < 0 or (align_req > 1 and d % align_req != 0) or d > 4095)
        if bkind == "spill":
            # Stack-placed `bytes` parameter (`stack(arch) p: N bytes`): reload pointer from `[sp + bval]`.
            def _load_spilled_ptr(dst_r):
                if self.arch == "x86_64":
                    if not (0 <= bval < (1 << 31)):
                        raise HLErr(f"{self.src}: line {line}: stack slot offset {bval} for `{buf_label}` out of signed 32-bit range")
                    self.emit(line, f"mov {dst_r}, qword ptr [rsp + {bval}]")
                else:
                    if not (0 <= bval <= 32760 and bval % 8 == 0):
                        raise HLErr(f"{self.src}: line {line}: AArch64 stack slot offset {bval} for `{buf_label}` exceeds 32760 or is not 8-byte aligned")
                    self.emit(line, f"ldr {dst_r}, [sp, {bval}]")
            if isinstance(idx_e, Num):
                disp = idx_e.val
                need_mat = _arm_needs_mat(disp) or (self.arch == "x86_64" and not _x86_disp32_ok(disp))
                if can_reuse:
                    _load_spilled_ptr(reuse_dst)
                    if need_mat:
                        self._emit_add_sub(line, "+", reuse_dst, reuse_dst, Num(disp, line))
                        yield reuse_dst, 0
                    else:
                        yield reuse_dst, disp
                    return
                with self._temp_reg(line, avoid=avoid, why=addr_why) as base_reg:
                    _load_spilled_ptr(base_reg)
                    if need_mat:
                        self._emit_add_sub(line, "+", base_reg, base_reg, Num(disp, line))
                        yield base_reg, 0
                    else:
                        yield base_reg, disp
                return
            # Unified `(idx_part, disp)` path for both `i` and `i + const` (only fold signed disp32 on x86_64).
            if (isinstance(idx_e, BinOp) and idx_e.op == "+" and isinstance(idx_e.right, Num)
                    and (self.arch != "x86_64" or _x86_disp32_ok(idx_e.right.val))):
                idx_part, disp = idx_e.left, idx_e.right.val
            else:
                idx_part, disp = idx_e, 0
            def _emit_comb(dst_r, base_r, idx_r):
                if self.arch == "x86_64":
                    d_sfx = f" + {disp}" if disp > 0 else (f" - {-disp}" if disp < 0 else "")
                    self.emit(line, f"lea {dst_r}, [{base_r} + {idx_r}{d_sfx}]")
                    return 0
                self.emit(line, f"add {dst_r}, {base_r}, {idx_r}")
                if _arm_needs_mat(disp):
                    self._emit_add_sub(line, "+", dst_r, dst_r, Num(disp, line))
                    return 0
                return disp
            with self._hold_expr(idx_part, why=f"index `{_expr_brief(idx_part)}` of `{buf_name}`") as ireg:
                if ireg in self._scratch_pool() and ireg not in avoid:
                    with self._temp_reg(line, avoid=tuple(avoid) + (ireg,), why=addr_why) as base_reg:
                        _load_spilled_ptr(base_reg)
                        out_disp = _emit_comb(ireg, base_reg, ireg)
                    yield ireg, out_disp
                    return
                if can_reuse and reuse_dst != ireg:
                    _load_spilled_ptr(reuse_dst)
                    out_disp = _emit_comb(reuse_dst, reuse_dst, ireg)
                    yield reuse_dst, out_disp
                    return
                with self._temp_reg(line, avoid=tuple(avoid) + (ireg,), why=addr_why) as base_reg:
                    _load_spilled_ptr(base_reg)
                    out_disp = _emit_comb(base_reg, base_reg, ireg)
                    yield base_reg, out_disp
            return
        if bkind == "buf":
            if isinstance(idx_e, Num):
                total_off = bval + idx_e.val
                if (allow_sp and not _arm_needs_mat(total_off)) or self.arch != "arm64":
                    yield ("sp" if self.arch == "arm64" else "rsp"), total_off
                    return
                if can_reuse and 0 <= total_off <= 4095:
                    self.emit(line, f"add {reuse_dst}, sp, {total_off}")
                    yield reuse_dst, 0
                    return
                with self._temp_reg(line, avoid=avoid, why=addr_why) as addr_reg:
                    if 0 <= total_off <= 4095:
                        self.emit(line, f"add {addr_reg}, sp, {total_off}")
                    else:
                        self._emit_imm(line, addr_reg, total_off)
                        self.emit(line, f"add {addr_reg}, sp, {addr_reg}")
                    yield addr_reg, 0
                return
            if can_reuse:
                if self.arch == "x86_64":
                    if isinstance(idx_e, Var) and self.var_loc.get(idx_e.name, (None,))[0] == "reg":
                        ireg = self.var_loc[idx_e.name][1]
                        disp_s = f" + {bval}" if bval else ""
                        self.emit(line, f"lea {reuse_dst}, [rsp + {ireg}{disp_s}]")
                    else:
                        self._eval_scalar(idx_e, reuse_dst)
                        disp_s = f" + {bval}" if bval else ""
                        self.emit(line, f"lea {reuse_dst}, [rsp + {reuse_dst}{disp_s}]")
                    yield reuse_dst, 0
                    return
                elif isinstance(idx_e, Var) and self.var_loc.get(idx_e.name, (None,))[0] == "reg" and 0 <= bval <= 4095:
                    ireg = self.var_loc[idx_e.name][1]
                    self.emit(line, f"add {reuse_dst}, sp, {bval}")
                    self.emit(line, f"add {reuse_dst}, {reuse_dst}, {ireg}")
                    yield reuse_dst, 0
                    return
            with self._hold_expr(idx_e, why=f"index `{_expr_brief(idx_e)}` of `{buf_name}`") as ireg:
                if self.arch == "x86_64" and ireg in self._scratch_pool() and ireg not in avoid:
                    disp_s = f" + {bval}" if bval else ""
                    self.emit(line, f"lea {ireg}, [rsp + {ireg}{disp_s}]")
                    yield ireg, 0
                    return
                with self._temp_reg(line, avoid=avoid, why=addr_why) as addr_reg:
                    if self.arch == "x86_64":
                        disp_s = f" + {bval}" if bval else ""
                        self.emit(line, f"lea {addr_reg}, [rsp + {ireg}{disp_s}]")
                    else:
                        self.emit(line, f"add {addr_reg}, sp, {bval}")
                        self.emit(line, f"add {addr_reg}, {addr_reg}, {ireg}")
                    yield addr_reg, 0
            return
        base_reg = bval
        if isinstance(idx_e, Num):
            disp = idx_e.val
            if not _arm_needs_mat(disp):
                yield base_reg, disp
                return
            if can_reuse and 0 <= disp <= 4095:
                self.emit(line, f"add {reuse_dst}, {base_reg}, {disp}")
                yield reuse_dst, 0
                return
            with self._temp_reg(line, avoid=avoid, why=addr_why) as addr_reg:
                if 0 <= disp <= 4095:
                    self.emit(line, f"add {addr_reg}, {base_reg}, {disp}")
                else:
                    self._emit_imm(line, addr_reg, disp)
                    self.emit(line, f"add {addr_reg}, {base_reg}, {addr_reg}")
                yield addr_reg, 0
            return
        if isinstance(idx_e, BinOp) and idx_e.op == "+" and isinstance(idx_e.right, Num):
            disp = idx_e.right.val
            if can_reuse and not (isinstance(idx_e.left, Var) and self.var_loc.get(idx_e.left.name, (None,))[0] == "reg"):
                self._eval_scalar(idx_e.left, reuse_dst)
                if self.arch == "x86_64":
                    self.emit(line, f"lea {reuse_dst}, [{base_reg} + {reuse_dst} + {disp}]")
                    yield reuse_dst, 0
                else:
                    self.emit(line, f"add {reuse_dst}, {base_reg}, {reuse_dst}")
                    if _arm_needs_mat(disp):
                        self._emit_add_sub(line, "+", reuse_dst, reuse_dst, Num(disp, line))
                        yield reuse_dst, 0
                    else:
                        yield reuse_dst, disp
                return
            with self._hold_expr(idx_e.left, why=f"index `{_expr_brief(idx_e.left)}` of `{buf_name}`") as ireg:
                if ireg in self._scratch_pool() and ireg not in avoid:
                    if self.arch == "x86_64":
                        self.emit(line, f"lea {ireg}, [{base_reg} + {ireg} + {disp}]")
                        yield ireg, 0
                    else:
                        self.emit(line, f"add {ireg}, {base_reg}, {ireg}")
                        if _arm_needs_mat(disp):
                            self._emit_add_sub(line, "+", ireg, ireg, Num(disp, line))
                            yield ireg, 0
                        else:
                            yield ireg, disp
                    return
                with self._temp_reg(line, avoid=avoid, why=addr_why) as addr_reg:
                    if self.arch == "x86_64":
                        self.emit(line, f"lea {addr_reg}, [{base_reg} + {ireg} + {disp}]")
                        yield addr_reg, 0
                    else:
                        self.emit(line, f"add {addr_reg}, {base_reg}, {ireg}")
                        if _arm_needs_mat(disp):
                            self._emit_add_sub(line, "+", addr_reg, addr_reg, Num(disp, line))
                            yield addr_reg, 0
                        else:
                            yield addr_reg, disp
            return
        if can_reuse and not (isinstance(idx_e, Var) and self.var_loc.get(idx_e.name, (None,))[0] == "reg"):
            self._eval_scalar(idx_e, reuse_dst)
            if self.arch == "x86_64":
                self.emit(line, f"lea {reuse_dst}, [{base_reg} + {reuse_dst}]")
            else:
                self.emit(line, f"add {reuse_dst}, {base_reg}, {reuse_dst}")
            yield reuse_dst, 0
            return
        with self._hold_expr(idx_e, why=f"index `{_expr_brief(idx_e)}` of `{buf_name}`") as ireg:
            if ireg in self._scratch_pool() and ireg not in avoid:
                if self.arch == "x86_64":
                    self.emit(line, f"lea {ireg}, [{base_reg} + {ireg}]")
                else:
                    self.emit(line, f"add {ireg}, {base_reg}, {ireg}")
                yield ireg, 0
                return
            with self._temp_reg(line, avoid=avoid, why=addr_why) as addr_reg:
                if self.arch == "x86_64":
                    self.emit(line, f"lea {addr_reg}, [{base_reg} + {ireg}]")
                else:
                    self.emit(line, f"add {addr_reg}, {base_reg}, {ireg}")
                yield addr_reg, 0

    def _emit_scalar_store(self, line, width, base, disp, val_r):
        if width == "u8":
            if self.arch == "x86_64":
                d_str = f" + {disp}" if disp else ""
                self.emit(line, f"mov byte ptr [{base}{d_str}], {X86_REG8[val_r]}")
            else:
                self.emit(line, f"strb {_arm_w(val_r)}, [{base}, {disp}]")
        elif width == "u32":
            if self.arch == "x86_64":
                d_str = f" + {disp}" if disp else ""
                self.emit(line, f"mov dword ptr [{base}{d_str}], {X86_REG32[val_r]}")
            else:
                self.emit(line, f"str {_arm_w(val_r)}, [{base}, {disp}]")
        elif width == "u64":
            if self.arch == "x86_64":
                d_str = f" + {disp}" if disp else ""
                self.emit(line, f"mov qword ptr [{base}{d_str}], {val_r}")
            else:
                self.emit(line, f"str {val_r}, [{base}, {disp}]")

    def _emit_add_sub(self, line, op, dst, lhs_reg, rhs_e, wrap=False):
        """Emit exact or wrapping add/sub into `dst` (with `lhs_reg` protected across `rhs_e` evaluation)."""
        is_add = op in ("+", "+%")
        mn = "add" if is_add else "sub"
        with self._protect(lhs_reg):
            if isinstance(rhs_e, Num):
                k = rhs_e.val
                if self.arch == "x86_64":
                    if lhs_reg != dst:
                        self.emit(line, f"mov {dst}, {lhs_reg}")
                    if -(1 << 31) <= k < (1 << 31):
                        if wrap:
                            self.emit(line, "wrap")
                        self.emit(line, f"{mn} {dst}, {k}")
                    else:
                        with self._temp_reg(line, avoid=(dst,)) as tr:
                            self._emit_imm(line, tr, k)
                            if wrap:
                                self.emit(line, "wrap")
                            self.emit(line, f"{mn} {dst}, {tr}")
                else:
                    if 0 <= k <= 4095:
                        if wrap:
                            self.emit(line, "wrap")
                        self.emit(line, f"{mn} {dst}, {lhs_reg}, {k}")
                    else:
                        with self._temp_reg(line, avoid=(dst, lhs_reg)) as tr:
                            self._emit_imm(line, tr, k)
                            if wrap:
                                self.emit(line, "wrap")
                            self.emit(line, f"{mn} {dst}, {lhs_reg}, {tr}")
                return
            avoid_r = (dst,) if (self.arch == "x86_64" and lhs_reg != dst) else ()
            with self._hold_expr(rhs_e, avoid=avoid_r) as rreg:
                if self.arch == "x86_64":
                    if lhs_reg != dst:
                        self.emit(line, f"mov {dst}, {lhs_reg}")
                    if wrap:
                        self.emit(line, "wrap")
                    self.emit(line, f"{mn} {dst}, {rreg}")
                else:
                    if wrap:
                        self.emit(line, "wrap")
                    self.emit(line, f"{mn} {dst}, {lhs_reg}, {rreg}")

    def _emit_const_mul(self, line, dst, lhs_reg, k):
        """Lower constant multiplication `x * k` deterministically via shifts and adds (zero hidden mul)."""
        if k == 0:
            self._emit_imm(line, dst, 0)
            return
        if k == 1:
            if lhs_reg != dst:
                self.emit(line, f"mov {dst}, {lhs_reg}")
            return
        if k > 0 and (k & (k - 1)) == 0:
            sh = k.bit_length() - 1
            if self.arch == "x86_64":
                if lhs_reg != dst:
                    self.emit(line, f"mov {dst}, {lhs_reg}")
                self.emit(line, f"shl {dst}, {sh}")
            else:
                self.emit(line, f"lsl {dst}, {lhs_reg}, {sh}")
            return
        bits = [b for b in range(64) if (k >> b) & 1]
        hi_b = bits[-1]
        rest_bits = list(reversed(bits[:-1]))

        def emit_body(base):
            if self.arch == "x86_64":
                self.emit(line, f"mov {dst}, {base}")
                if hi_b > 0:
                    self.emit(line, f"shl {dst}, {hi_b}")
            else:
                if hi_b > 0:
                    self.emit(line, f"lsl {dst}, {base}, {hi_b}")
                else:
                    self.emit(line, f"mov {dst}, {base}")
            if any(b > 0 for b in rest_bits):
                with self._protect(dst):
                    with self._temp_reg(line, avoid=(dst, base)) as t2:
                        for b in rest_bits:
                            if b == 0:
                                if self.arch == "x86_64":
                                    self.emit(line, f"add {dst}, {base}")
                                else:
                                    self.emit(line, f"add {dst}, {dst}, {base}")
                            elif self.arch == "x86_64":
                                self.emit(line, f"mov {t2}, {base}")
                                self.emit(line, f"shl {t2}, {b}")
                                self.emit(line, f"add {dst}, {t2}")
                            else:
                                self.emit(line, f"lsl {t2}, {base}, {b}")
                                self.emit(line, f"add {dst}, {dst}, {t2}")
            else:
                for b in rest_bits:
                    if self.arch == "x86_64":
                        self.emit(line, f"add {dst}, {base}")
                    else:
                        self.emit(line, f"add {dst}, {dst}, {base}")

        if lhs_reg == dst:
            with self._protect(dst):
                with self._temp_reg(line, avoid=(dst,)) as base:
                    self.emit(line, f"mov {base}, {lhs_reg}")
                    emit_body(base)
        else:
            with self._protect(lhs_reg):
                emit_body(lhs_reg)

    def _fold_const_num(self, e):
        """Fold pure compile-time integer literal trees (e.g. `4096 * 6 -> 24576`) without
        touching unsupported operators (`*%`) or out-of-range exact results."""
        if isinstance(e, Num):
            return e
        if isinstance(e, BinOp) and e.op in ("+", "-", "+%", "-%", "*", "/", "%", "<<", ">>", "&", "|", "^"):
            l = self._fold_const_num(e.left)
            r = self._fold_const_num(e.right)
            if isinstance(l, Num) and isinstance(r, Num):
                if e.op in ("/", "%") and (r.val <= 0 or (r.val & (r.val - 1)) != 0):
                    return e
                v = _const_eval_binop(e.op, l.val, r.val)
                if v is not None and 0 <= v < (1 << 64):
                    return Num(v, e.line)
            if l is not e.left or r is not e.right:
                return BinOp(e.op, l, r, e.line)
        return e

    def _eval_scalar(self, e, dst):
        """Evaluate scalar expression `e` into register `dst` using the Wirth scratch-register stack."""
        if isinstance(e, BinOp):
            e = self._fold_const_num(e)
        if isinstance(e, RawReg):
            if e.reg != dst:
                self.emit(e.line, f"mov {dst}, {e.reg}")
            return
        if isinstance(e, Num):
            self._emit_imm(e.line, dst, e.val)
            return
        if isinstance(e, Var):
            ty = self.var_ty.get(e.name)
            if ty in ("u32x4", "u32x16"):
                raise HLErr(
                    f"{self.src}: line {e.line}: vector variable `{e.name}` (type `{ty}`) cannot be used "
                    f"in a scalar `u64` context (keep it in `{ty}` vector operations or store with `.{ty}(off) := {e.name}`)"
                )
            self._load_var(e.line, e.name, dst)
            return
        if isinstance(e, IndexLoad):
            if e.width == "u16":
                raise HLErr(
                    f"{self.src}: line {e.line}: `{e.buf}.u16(...)` is not a single-instruction load: "
                    f"write `{e.buf}[off] + ({e.buf}[off + 1] << 8)` explicitly, "
                    f"or import `load_u16_le(buf, off)` from `std/bytes.ode`"
                )
            reuse = dst if e.width in ("u8", "u32", "u64") else None
            allow_sp = (self.arch != "arm64" or e.width == "u64")
            align_req = {"u32": 4, "u64": 8}.get(e.width, 1)
            with self._emit_addr_held(e.line, e.buf, e.idx, reuse_dst=reuse, allow_sp=allow_sp, align_req=align_req) as (base, disp):
                if e.width == "u8":
                    if self.arch == "x86_64":
                        d_str = f" + {disp}" if disp else ""
                        self.emit(e.line, f"movzx {X86_REG32[dst]}, byte ptr [{base}{d_str}]")
                    else:
                        self.emit(e.line, f"ldrb {_arm_w(dst)}, [{base}, {disp}]")
                elif e.width == "u32":
                    if self.arch == "x86_64":
                        d_str = f" + {disp}" if disp else ""
                        self.emit(e.line, f"mov {X86_REG32[dst]}, dword ptr [{base}{d_str}]")
                    else:
                        self.emit(e.line, f"ldr {_arm_w(dst)}, [{base}, {disp}]")
                elif e.width == "u64":
                    if self.arch == "x86_64":
                        d_str = f" + {disp}" if disp else ""
                        self.emit(e.line, f"mov {dst}, qword ptr [{base}{d_str}]")
                    else:
                        self.emit(e.line, f"ldr {dst}, [{base}, {disp}]")
                else:
                    raise HLErr(f"{self.src}: line {e.line}: cannot load `{e.width}` into scalar register")
            return
        if isinstance(e, BinOp):
            if e.op in ("+", "-", "+%", "-%"):
                wrap = e.op in ("+%", "-%")
                lhs_e, rhs_e = e.left, e.right
                if (
                    e.op in ("+", "+%")
                    and (isinstance(lhs_e, Num) or (isinstance(lhs_e, Var) and self.var_loc.get(lhs_e.name, (None,))[0] != "reg"))
                    and isinstance(rhs_e, BinOp)
                ):
                    lhs_e, rhs_e = rhs_e, lhs_e
                if isinstance(lhs_e, Var) and self.var_loc.get(lhs_e.name, (None,))[0] == "reg":
                    lreg = self.var_loc[lhs_e.name][1]
                    self._emit_add_sub(e.line, e.op, dst, lreg, rhs_e, wrap=wrap)
                elif self._expr_reads_reg(rhs_e, dst):
                    with self._temp_reg(e.line, avoid=(dst,), why=f"left side `{_expr_brief(lhs_e)}` of `{e.op}`") as tr:
                        self._eval_scalar(lhs_e, tr)
                        self._emit_add_sub(e.line, e.op, dst, tr, rhs_e, wrap=wrap)
                else:
                    self._eval_scalar(lhs_e, dst)
                    with self._protect(dst, why=f"left side `{_expr_brief(lhs_e)}` of `{e.op}`"):
                        self._emit_add_sub(e.line, e.op, dst, dst, rhs_e, wrap=wrap)
                return
            if e.op == "*":
                if isinstance(e.right, Num):
                    fac, k = e.left, e.right.val
                elif isinstance(e.left, Num):
                    fac, k = e.right, e.left.val
                else:
                    raise HLErr(
                        f"{self.src}: line {e.line}: exact scalar `*` requires a compile-time constant factor "
                        f"(use wrapping `*%` for mod-2^w multiplication with two variables; or where a factor takes "
                        f"a few known values, dispatch per constant in a small helper `fn`, or `select(b == 0, 0, a)` for a 0/1 flag)"
                    )
                if isinstance(fac, Var) and self.var_loc.get(fac.name, (None,))[0] == "reg":
                    self._emit_const_mul(e.line, dst, self.var_loc[fac.name][1], k)
                else:
                    self._eval_scalar(fac, dst)
                    self._emit_const_mul(e.line, dst, dst, k)
                return
            if e.op in ("/", "%"):
                if not isinstance(e.right, Num) or e.right.val <= 0 or (e.right.val & (e.right.val - 1)) != 0:
                    divisor = str(e.right.val) if isinstance(e.right, Num) else (
                        e.right.name if isinstance(e.right, Var) else 'an expression')
                    raise HLErr(
                        f"{self.src}: line {e.line}: scalar `{e.op}` requires a power-of-two constant "
                        f"divisor, got {divisor}. A shift or mask is equivalent only for a power of two."
                    )
                if e.op == "/":
                    self._eval_scalar(BinOp(">>", e.left, Num(e.right.val.bit_length() - 1, e.line), e.line), dst)
                else:
                    self._eval_scalar(BinOp("&", e.left, Num(e.right.val - 1, e.line), e.line), dst)
                return
            if e.op in ("<<", ">>"):
                if not isinstance(e.right, Num):
                    raise HLErr(
                        f"{self.src}: line {e.line}: shift amount `{_expr_brief(e.right)}` must be a "
                        f"compile-time constant in `0..63` (use a `const`/`let` constant, `unroll`, or a small `if` ladder over concrete shift counts)"
                    )
                k = e.right.val
                if k < 0 or k > 63:
                    raise HLErr(
                        f"{self.src}: line {e.line}: shift amount `{k}` out of range (must be in `0..63`)"
                    )
                if isinstance(e.left, Var) and self.var_loc.get(e.left.name, (None,))[0] == "reg":
                    lreg = self.var_loc[e.left.name][1]
                else:
                    self._eval_scalar(e.left, dst)
                    lreg = dst
                if k == 0:
                    if lreg != dst:
                        self.emit(e.line, f"mov {dst}, {lreg}")
                    return
                if self.arch == "x86_64":
                    if lreg != dst:
                        self.emit(e.line, f"mov {dst}, {lreg}")
                    self.emit(e.line, f"{'shl' if e.op == '<<' else 'shr'} {dst}, {k}")
                else:
                    self.emit(e.line, f"{'lsl' if e.op == '<<' else 'lsr'} {dst}, {lreg}, {k}")
                return
            if e.op in ("&", "|", "^"):
                lhs_e, rhs_e = e.left, e.right
                if isinstance(lhs_e, Num) and not isinstance(rhs_e, Num):
                    lhs_e, rhs_e = rhs_e, lhs_e
                elif (
                    isinstance(lhs_e, Var)
                    and self.var_loc.get(lhs_e.name, (None,))[0] != "reg"
                    and isinstance(rhs_e, BinOp)
                ):
                    lhs_e, rhs_e = rhs_e, lhs_e

                def emit_bitop(lreg):
                    with self._protect(lreg, why=f"left side `{_expr_brief(lhs_e)}` of `{e.op}`"):
                        if self.arch == "x86_64":
                            mn = {"&": "and", "|": "or", "^": "xor"}[e.op]
                            if isinstance(rhs_e, Num):
                                k = rhs_e.val
                                if e.op == "&" and k == 0xFFFFFFFF:
                                    # 1-instruction 32-bit zero-extending move (`D = low32(S)` in core/x86.tab),
                                    # proved directly by Core.lean & ode-verify2 with zero temp register!
                                    self.emit(e.line, f"mov {X86_REG32[dst]}, {X86_REG32[lreg]}")
                                elif -(1 << 31) <= k < (1 << 31):
                                    if lreg != dst:
                                        self.emit(e.line, f"mov {dst}, {lreg}")
                                    self.emit(e.line, f"{mn} {dst}, {k}")
                                elif lreg != dst:
                                    # Materialize 64-bit mask directly into `dst`, then `and/or/xor dst, lreg`
                                    # (saves both a `mov` and a scratch register when `lreg != dst`).
                                    self._emit_imm(e.line, dst, k)
                                    self.emit(e.line, f"{mn} {dst}, {lreg}")
                                else:
                                    with self._temp_reg(e.line, avoid=(dst,), why=f"immediate `{k}` for `{e.op}`") as tr2:
                                        self._emit_imm(e.line, tr2, k)
                                        self.emit(e.line, f"{mn} {dst}, {tr2}")
                            else:
                                avoid_r = (dst,) if lreg != dst else ()
                                with self._hold_expr(rhs_e, avoid=avoid_r, why=f"right side `{_expr_brief(rhs_e)}` of `{e.op}`") as rreg:
                                    if lreg != dst:
                                        self.emit(e.line, f"mov {dst}, {lreg}")
                                    self.emit(e.line, f"{mn} {dst}, {rreg}")
                        else:
                            mn = {"&": "and", "|": "orr", "^": "eor"}[e.op]
                            if isinstance(rhs_e, Num):
                                k = rhs_e.val
                                if e.op == "&" and k == 0xFFFFFFFF:
                                    # 1-instruction 32-bit zero-extending move (`D = low32(S)` in arm64/arm64.tab),
                                    # proved directly by Core.lean & ode-verify2 with zero temp register.
                                    self.emit(e.line, f"mov {_arm_w(dst)}, {_arm_w(lreg)}")
                                else:
                                    with self._temp_reg(e.line, avoid=(dst, lreg), why=f"immediate `{k}` for `{e.op}`") as tr2:
                                        self._emit_imm(e.line, tr2, k)
                                        self.emit(e.line, f"{mn} {dst}, {lreg}, {tr2}")
                            else:
                                with self._hold_expr(rhs_e, why=f"right side `{_expr_brief(rhs_e)}` of `{e.op}`") as rreg:
                                    self.emit(e.line, f"{mn} {dst}, {lreg}, {rreg}")

                if isinstance(lhs_e, Var) and self.var_loc.get(lhs_e.name, (None,))[0] == "reg":
                    emit_bitop(self.var_loc[lhs_e.name][1])
                elif self._expr_reads_reg(rhs_e, dst):
                    with self._temp_reg(e.line, avoid=(dst,), why=f"left side `{_expr_brief(lhs_e)}` of `{e.op}`") as tr:
                        self._eval_scalar(lhs_e, tr)
                        emit_bitop(tr)
                else:
                    self._eval_scalar(lhs_e, dst)
                    emit_bitop(dst)
                return
            if e.op == "*%":
                lhs_e, rhs_e = e.left, e.right
                if isinstance(lhs_e, Num) and not isinstance(rhs_e, Num):
                    lhs_e, rhs_e = rhs_e, lhs_e
                elif (
                    isinstance(lhs_e, Var)
                    and self.var_loc.get(lhs_e.name, (None,))[0] != "reg"
                    and isinstance(rhs_e, BinOp)
                ):
                    lhs_e, rhs_e = rhs_e, lhs_e

                def emit_mul64(lreg):
                    with self._protect(lreg, why=f"left side `{_expr_brief(lhs_e)}` of `*%`"):
                        if self.arch == "x86_64":
                            avoid_r = (dst,) if lreg != dst else ()
                            with self._hold_expr(rhs_e, avoid=avoid_r, why=f"right side `{_expr_brief(rhs_e)}` of `*%`") as rreg:
                                if lreg != dst:
                                    self.emit(e.line, f"mov {dst}, {lreg}")
                                self.emit(e.line, f"imul {dst}, {rreg}")
                        else:
                            with self._hold_expr(rhs_e, why=f"right side `{_expr_brief(rhs_e)}` of `*%`") as rreg:
                                self.emit(e.line, f"mul {dst}, {lreg}, {rreg}")

                if isinstance(lhs_e, Var) and self.var_loc.get(lhs_e.name, (None,))[0] == "reg":
                    emit_mul64(self.var_loc[lhs_e.name][1])
                elif self._expr_reads_reg(rhs_e, dst):
                    with self._temp_reg(e.line, avoid=(dst,), why=f"left side `{_expr_brief(lhs_e)}` of `*%`") as tr:
                        self._eval_scalar(lhs_e, tr)
                        emit_mul64(tr)
                else:
                    self._eval_scalar(lhs_e, dst)
                    emit_mul64(dst)
                return
            raise HLErr(f"{self.src}: line {e.line}: unsupported scalar operator `{e.op}`")
        if isinstance(e, Cmp):
            self._eval_select(Select(e, Num(1, e.line), Num(0, e.line), e.line), dst)
            return
        if isinstance(e, Select):
            self._eval_select(e, dst)
            return
        if isinstance(e, Call):
            self._emit_call(e, dst)
            return
        raise HLErr(f"{self.src}: line {getattr(e, 'line', 0)}: unsupported scalar expression")

    def _emit_cmp(self, line, left_e, right_e):
        """Emit `cmp a, b` cleanly via the scratch-register stack."""
        with self._hold_expr(left_e) as lreg:
            if isinstance(right_e, Num):
                k = right_e.val
                if self.arch == "x86_64" and -(1 << 31) <= k < (1 << 31):
                    self.emit(line, f"cmp {lreg}, {k}")
                    return
                if self.arch == "arm64" and 0 <= k <= 4095:
                    self.emit(line, f"cmp {lreg}, {k}")
                    return
                with self._temp_reg(line, avoid=(lreg,)) as tr:
                    self._emit_imm(line, tr, k)
                    self.emit(line, f"cmp {lreg}, {tr}")
                return
            with self._hold_expr(right_e) as rreg:
                self.emit(line, f"cmp {lreg}, {rreg}")

    def _eval_select(self, sel, dst):
        """Lower `select(cmp, t_expr, f_expr)` branchlessly 1-to-1 to `cmp + cmov* / csel`
        in one fixed deterministic order: `else_e`, then `then_e`, then `cmp`, then `cmov`/`csel`."""
        c = sel.cond
        if isinstance(c, NotOp):
            self._eval_select(Select(c.expr, sel.else_e, sel.then_e, sel.line), dst)
            return
        if isinstance(c, BoolOp):
            raise HLErr(
                f"{self.src}: line {sel.line}: `select(...)` takes a single comparison (`a == b`, `a <= b`, ...), "
                f"lowering 1-to-1 to one `cmp` + `cmov`/`csel` (not `{c.op}`); "
                f"for a range check write `select((c -% lo) <= (hi - lo), ...)` with explicit `-%`/`+%` in dead arms, "
                f"or chain separate `select`s"
            )
        assert isinstance(c, Cmp)
        cmp_l, cmp_op, cmp_r = c.left, c.op, c.right
        if isinstance(cmp_l, Num) and not isinstance(cmp_r, Num):
            flip = {"==": "==", "!=": "!=", "<": ">", "<=": ">=", ">": "<", ">=": "<="}[cmp_op]
            cmp_l, cmp_op, cmp_r = cmp_r, flip, cmp_l

        else_is_dst = (
            (isinstance(sel.else_e, Var) and self.var_loc.get(sel.else_e.name) == ("reg", dst))
            or (isinstance(sel.else_e, RawReg) and sel.else_e.reg == dst)
        )
        dst_read_later = (
            self._expr_reads_reg(cmp_l, dst)
            or self._expr_reads_reg(cmp_r, dst)
            or self._expr_reads_reg(sel.then_e, dst)
        )

        def _then_is_flag_safe(e):
            if isinstance(e, RawReg):
                return True
            if isinstance(e, Var):
                return self.var_loc.get(e.name, (None,))[0] in ("reg", "spill")
            if isinstance(e, Num):
                x = e.val & ((1 << 64) - 1)
                return x < (1 << 31) if self.arch == "x86_64" else x <= 65535
            return False

        def emit_into(out_reg):
            out_is_else = (
                (isinstance(sel.else_e, Var) and self.var_loc.get(sel.else_e.name) == ("reg", out_reg))
                or (isinstance(sel.else_e, RawReg) and sel.else_e.reg == out_reg)
            )
            if not out_is_else:
                self._eval_scalar(sel.else_e, out_reg)
            with self._protect(out_reg, why=f"else arm `{_expr_brief(sel.else_e)}` of `select`"):
                def _emit_cmov(t_reg):
                    if self.arch == "x86_64":
                        cc = {"==": "e", "!=": "ne", "<": "b", "<=": "be", ">": "a", ">=": "ae"}[cmp_op]
                        self.emit(sel.line, f"cmov{cc} {out_reg}, {t_reg}")
                    else:
                        cc = {"==": "eq", "!=": "ne", "<": "lo", "<=": "ls", ">": "hi", ">=": "hs"}[cmp_op]
                        self.emit(sel.line, f"csel {out_reg}, {t_reg}, {out_reg}, {cc}")

                if _then_is_flag_safe(sel.then_e):
                    # Load simple Num/Var `then` arm AFTER `cmp` (`mov`/`ldr` preserve `zf`/`cf`),
                    # freeing a full scratch register during condition evaluation (e.g. two `stack var`s).
                    self._emit_cmp(sel.line, cmp_l, cmp_r)
                    with self._hold_expr(sel.then_e, avoid=(out_reg,), why=f"then arm `{_expr_brief(sel.then_e)}` of `select`") as t_reg:
                        _emit_cmov(t_reg)
                else:
                    with self._hold_expr(sel.then_e, avoid=(out_reg,), why=f"then arm `{_expr_brief(sel.then_e)}` of `select`") as t_reg:
                        self._emit_cmp(sel.line, cmp_l, cmp_r)
                        _emit_cmov(t_reg)

        if not else_is_dst and dst_read_later:
            with self._temp_reg(sel.line, avoid=(dst,), why=f"result of `select({_expr_brief(c)}, ...)`") as out_reg:
                emit_into(out_reg)
                self.emit(sel.line, f"mov {dst}, {out_reg}")
        else:
            emit_into(dst)

    def _emit_branch(self, cond, target_lbl, jump_if_true):
        """Emit macro-fused `cmp` + conditional branch (handling `&&`, `||`, `!`)."""
        if isinstance(cond, NotOp):
            self._emit_branch(cond.expr, target_lbl, not jump_if_true)
            return
        if isinstance(cond, BoolOp):
            if (cond.op == "&&" and not jump_if_true) or (cond.op == "||" and jump_if_true):
                self._emit_branch(cond.left, target_lbl, jump_if_true)
                self._emit_branch(cond.right, target_lbl, jump_if_true)
            else:
                fall = self.fresh_label("sc")
                self._emit_branch(cond.left, fall, not jump_if_true)
                self._emit_branch(cond.right, target_lbl, jump_if_true)
                self.emit(cond.line, f"{fall}:")
            return
        assert isinstance(cond, Cmp)
        cmp_l, cmp_op, cmp_r = cond.left, cond.op, cond.right
        if isinstance(cmp_l, Num) and not isinstance(cmp_r, Num):
            flip = {"==": "==", "!=": "!=", "<": ">", "<=": ">=", ">": "<", ">=": "<="}[cmp_op]
            cmp_l, cmp_op, cmp_r = cmp_r, flip, cmp_l
        if not jump_if_true:
            cmp_op = {"==": "!=", "!=": "==", "<": ">=", "<=": ">", ">": "<=", ">=": "<"}[cmp_op]
        self._emit_cmp(cond.line, cmp_l, cmp_r)
        if self.arch == "x86_64":
            jcc = {"==": "je", "!=": "jne", "<": "jb", "<=": "jbe", ">": "ja", ">=": "jae"}[cmp_op]
            self.emit(cond.line, f"{jcc} {target_lbl}")
        else:
            bcc = {"==": "b.eq", "!=": "b.ne", "<": "b.lo", "<=": "b.ls", ">": "b.hi", ">=": "b.hs"}[cmp_op]
            self.emit(cond.line, f"{bcc} {target_lbl}")

    def _call_clobbered_regs(self, call):
        c_abi_regs = ARM_ARGS if self.arch == "arm64" else X86_ARGS
        arg_regs = self.callee_arg_regs.get(call.name, c_abi_regs)
        default_clob = (
            set(ARM_ARGS + ARM_SCRATCH + ARM_CALLER_POOL) if self.arch == "arm64"
            else set(X86_ARGS + X86_SCRATCH + X86_CALLER_POOL)
        )
        clob = set(self.callee_clobbers.get(call.name, default_clob))
        for idx, ae in enumerate(call.args):
            if idx < len(arg_regs):
                areg = arg_regs[idx]
                if not (isinstance(ae, Var) and self.var_loc.get(ae.name) == ("reg", areg)):
                    clob.add(areg)
        return clob

    def _loop_body_clobbered_regs(self, stmts):
        """Return all GP registers clobbered along any back-edge path of a loop body
        (scratch regs plus non-tail call clobbers and argument-marshaling regs)."""
        clob = set(self._scratch_pool())

        def walk_expr(e):
            if e is None:
                return
            for c in _collect_real_calls_expr(e, self.fn_names):
                clob.update(self._call_clobbered_regs(c))

        def walk_stmts(sts):
            for st in sts:
                if isinstance(st, (LetStmt, AssignStmt)):
                    walk_expr(st.expr)
                elif isinstance(st, StoreStmt):
                    walk_expr(st.idx)
                    walk_expr(st.expr)
                elif isinstance(st, ExprStmt):
                    walk_expr(st.expr)
                elif isinstance(st, IfStmt):
                    walk_expr(st.cond)
                    if not _stmts_always_exit(st.then_body):
                        walk_stmts(st.then_body)
                    if not _stmts_always_exit(st.else_body):
                        walk_stmts(st.else_body)
                elif isinstance(st, WhileStmt):
                    walk_expr(st.cond)
                    walk_stmts(st.body)
                elif isinstance(st, ForStmt):
                    walk_expr(st.lo)
                    walk_expr(st.hi)
                    walk_stmts(st.body)
                elif isinstance(st, BlockStmt):
                    walk_stmts(st.body)
                elif isinstance(st, (ReturnStmt, BreakStmt, ContinueStmt, JoinStmt, CheckStmt, BufStmt)):
                    continue

        walk_stmts(stmts)
        return clob

    def _emit_call(self, call, dst=None, tail=False):
        if call.name in self.spec_def_names and not self._own_fn(call.name):
            shown = self.spec_def_names[call.name]
            raise HLErr(
                f"{self.src}: line {call.line}: `{self.fn_name}` calls `{shown}`, which is a specification `spec fn`: "
                f"executable code calls only `fn`s — write a `fn` that computes it with `ensures result == {shown}(...)` and call that"
            )
        # Emit a call only if the allocator accounted for it as a call.
        if not _calls_a_fn(call.name, self.fn_names):
            if call.name in _VEC4_INTRINSICS or call.name in _VEC16_INTRINSICS:
                raise HLErr(f"{self.src}: line {call.line}: `{call.name}` gives a vector where a scalar is required")
            cands = [nm for nm in self.callee_param_names
                     if nm.endswith(call.name) or call.name.endswith(nm)]
            hint = f" (did you mean `{cands[0]}`?)" if len(cands) == 1 else ""
            raise HLErr(f"{self.src}: line {call.line}: unknown function `{call.name}`{hint}")
        c_abi_regs = ARM_ARGS if self.arch == "arm64" else X86_ARGS
        arg_regs = self.callee_arg_regs.get(call.name, c_abi_regs)
        exp_params = self.callee_param_names.get(call.name)
        if exp_params is not None and len(call.args) != len(exp_params):
            p_desc = ", ".join(exp_params)
            raise HLErr(
                f"{self.src}: line {call.line}: call `{call.name}` expects {len(exp_params)} argument(s) "
                f"({p_desc}), got {len(call.args)}"
            )
        if len(call.args) > len(arg_regs):
            error = HLErr(
                f"{self.src}: line {call.line}: call `{call.name}` has too many arguments "
                f"(max {len(arg_regs)}, got {len(call.args)})"
            )
            error.needs_convention = call.name
            raise error
        pending = []  # list of [areg, expr, src_regs_set]
        for idx, ae in enumerate(call.args):
            areg = arg_regs[idx]
            if isinstance(ae, Var) and self.var_loc.get(ae.name) == ("reg", areg):
                continue
            sregs = {
                self.var_loc[v][1]
                for v in _used_vars_expr(ae)
                if v in self.var_loc and self.var_loc[v][0] == "reg"
            }
            pending.append([areg, ae, sregs])

        parked_temps = []
        locked_arg_regs = []
        # Protect all registers already holding pass-through args or about to hold marshaled args
        # so borrowed caller-saved scratch registers cannot clobber call argument registers.
        already_in_place = set()
        for idx, ae in enumerate(call.args):
            areg = arg_regs[idx]
            if isinstance(ae, Var) and self.var_loc.get(ae.name) == ("reg", areg):
                already_in_place.add(areg)
        try:
            for areg in already_in_place:
                if areg not in self._live_temps:
                    self._live_temps[areg] = f"pass-through arg `{areg}` for call `{call.name}`"
                    locked_arg_regs.append(areg)
            while pending:
                progressed = False
                for k in range(len(pending)):
                    areg, ae, _ = pending[k]
                    if not any(areg in pending[j][2] for j in range(len(pending)) if j != k):
                        self._eval_scalar(ae, areg)
                        pending.pop(k)
                        if areg not in self._live_temps:
                            self._live_temps[areg] = f"marshaled arg `{areg}` for call `{call.name}`"
                            locked_arg_regs.append(areg)
                        progressed = True
                        break
                if not progressed:
                    park_idx = next((k for k, (_, ae, _) in enumerate(pending) if isinstance(ae, Var)), 0)
                    park_reg = pending[park_idx][0]
                    pool = self._scratch_pool()
                    tmp = next((cand for cand in pool if cand not in self._live_temps), None)
                    if tmp is None:
                        raise HLErr(f"{self.src}: line {call.line}: call argument cycle exceeds scratch pool")
                    self._live_temps[tmp] = f"parked arg reg `{park_reg}` for call `{call.name}`"
                    parked_temps.append(tmp)
                    self.emit(call.line, f"mov {tmp}, {park_reg}")
                    for j in range(len(pending)):
                        if park_reg in pending[j][2]:
                            pending[j][1] = _replace_reg_var_expr(pending[j][1], self.var_loc, park_reg, tmp)
                            if self._expr_reads_reg(pending[j][1], park_reg):
                                raise HLErr(
                                    f"{self.src}: line {call.line}: internal error: call argument still reads parked register `{park_reg}`"
                                )
                            pending[j][2].discard(park_reg)
                            pending[j][2].add(tmp)
                    areg, ae, _ = pending.pop(park_idx)
                    self._eval_scalar(ae, areg)
                    if areg not in self._live_temps:
                        self._live_temps[areg] = f"marshaled arg `{areg}` for call `{call.name}`"
                        locked_arg_regs.append(areg)
        finally:
            for tmp in parked_temps:
                self._live_temps.pop(tmp, None)
            for areg in locked_arg_regs:
                self._live_temps.pop(areg, None)

        if tail:
            self._emit_epilogue(call.line)
            self.emit(call.line, f"{'b' if self.arch == 'arm64' else 'jmp'} {call.name}")
            return
        self.emit(call.line, f"{'bl' if self.arch == 'arm64' else 'call'} {call.name}")
        for r in self._call_clobbered_regs(call):
            self.reg_owner.pop(r, None)
        ret_reg = "x0" if self.arch == "arm64" else "rax"
        if dst is not None and dst != ret_reg:
            self.emit(call.line, f"mov {dst}, {ret_reg}")

    # -- Vector Lowering (`u32x4` and `u32x16`) --
    def _vec_scratch_pool(self, ty):
        return self._vec_scratch16 if ty == 'u32x16' else self._vec_scratch4

    def _vec_scratch(self, ty, line, avoid=()):
        pool = self._vec_scratch_pool(ty)
        busy = {_vec_alias_key(r) for r in (*self._vec_scratch_held, *avoid)}
        if self.vector_inputs:
            for name in self.vector_inputs[self._vec_site]:
                kind, reg = self.var_loc[name]
                if kind == 'reg':
                    busy.add(_vec_alias_key(reg))
        for r in pool:
            if _vec_alias_key(r) not in busy:
                self._vec_temps.add((self._vec_site, r))
                return r
        raise HLErr(f"{self.src}: line {line}: no {ty} scratch register (already using {', '.join(pool)}); "
                    "use a named result or shorten the live ranges of vector locals")

    @contextlib.contextmanager
    def _protect_vec(self, reg):
        added = reg not in self._vec_scratch_held
        if added:
            self._vec_scratch_held.add(reg)
        try:
            yield reg
        finally:
            if added:
                self._vec_scratch_held.discard(reg)

    @contextlib.contextmanager
    def _hold_vec_expr(self, e, ty, line=0, avoid=()):
        """Yield a register holding vector expr `e` (zero-copy if already in a named register),
        protecting any allocated vector scratch register in `_vec_scratch_held` so nested
        subexpressions can never silently clobber it."""
        if isinstance(e, Var) and e.name in self.var_loc:
            vty = self.var_ty.get(e.name)
            if vty != ty:
                raise HLErr(
                    f"{self.src}: line {getattr(e, 'line', line)}: vector width mismatch: `{e.name}` has type `{vty}` "
                    f"where `{ty}` is required (128-bit `u32x4` and 512-bit `u32x16` cannot be mixed)"
                )
            if self.var_loc[e.name][0] == "reg":
                reg = self.var_loc[e.name][1]
                if reg not in avoid:
                    yield reg
                    return
        vr = self._vec_scratch(ty, getattr(e, 'line', line), avoid)
        self._eval_vec(e, vr, ty)
        with self._protect_vec(vr):
            yield vr

    def _in_place_vec_rule(self, line, nm):
        rest = ", y" if _IN_PLACE_VEC4[nm] == 2 else ", y, z"
        return (
            f"{self.src}: line {line}: `{nm}` is one instruction that changes its first operand where it is: "
            f"write `x := {nm}(x{rest})`, the variable assigned being the one given first "
            f"(to keep the old value of `x`, copy it before: `let old: u32x4 := x`)"
        )

    def _emit_in_place_vec(self, st, dst, ty):
        """`x := NAME(x, y[, z])` for the instructions of `_IN_PLACE_VEC4`: one instruction, on `x` where it is."""
        nm, args, line = st.expr.name, st.expr.args, st.line
        if self.arch != "arm64":
            raise HLErr(
                f"{self.src}: line {line}: `{nm}` is an `arm64` instruction; x86-64 has `sha256rnds2`, `sha256msg1` and "
                f"`sha256msg2`, which are written as instructions (`sha256rnds2` takes its third operand in `xmm0`)"
            )
        if ty != "u32x4" or len(args) != _IN_PLACE_VEC4[nm]:
            raise HLErr(f"{self.src}: line {line}: `{nm}` takes {_IN_PLACE_VEC4[nm]} `u32x4` values")
        if not (isinstance(args[0], Var) and args[0].name == st.target):
            raise HLErr(self._in_place_vec_rule(line, nm))
        self._load_var(line, st.target, dst)        # (a variable in the frame; one in its register is there already)
        with self._protect_vec(dst) if dst in self._vec_scratch_pool(ty) else contextlib.nullcontext():
            with self._hold_vec_expr(args[1], ty, line) as y:
                if nm == "sha256su0":
                    self.emit(line, f"sha256su0 {dst}.4s, {y}.4s")
                    return
                with self._hold_vec_expr(args[2], ty, line) as z:
                    if nm == "sha256su1":
                        self.emit(line, f"sha256su1 {dst}.4s, {y}.4s, {z}.4s")
                    else:
                        self.emit(line, f"{nm} q{dst[1:]}, q{y[1:]}, {z}.4s")

    def _own_fn(self, name):
        """Is `name` a function of the source? A call of it is then a call, whatever built-in operation has
        the name too."""
        return self.fn_names is not None and name in self.fn_names

    def _vec_expr_uses_reg(self, e, reg):
        if isinstance(e, Var):
            return self.var_loc.get(e.name) == ("reg", reg)
        return any(self._vec_expr_uses_reg(ch, reg) for ch in expr_children(e))

    def _indexed_add(self, line, dst, args):
        """The operands of x86.tab's paddd512m, with no address or load instructions."""
        if self.arch != 'x86_64':
            raise HLErr(f"{self.src}: line {line}: `vpaddd` needs x86-64 AVX-512")
        if (len(args) != 2 or not isinstance(args[0], Var) or self.var_ty.get(args[0].name) != 'u32x16'
                or self.var_loc[args[0].name][0] != 'reg' or not isinstance(args[1], IndexLoad)
                or args[1].width != 'u32x16'):
            raise HLErr(f"{self.src}: line {line}: `vpaddd(v, buf.u32x16(i + k))` takes a u32x16 register and an indexed load")
        v, load = args
        idx, disp = load.idx, 0
        if isinstance(idx, BinOp) and idx.op in ('+', '-') and isinstance(idx.right, Num):
            idx, disp = idx.left, idx.right.val if idx.op == '+' else -idx.right.val
        if (not isinstance(idx, Var) or self.var_ty.get(idx.name) not in SCALAR_LOCAL_TYPES
                or self.var_loc[idx.name][0] != 'reg'):
            raise HLErr(f"{self.src}: line {line}: `vpaddd` needs an index register plus a constant byte offset; "
                        "for index zero use `var i: u64 := 0`")
        kind, base = self.var_loc.get(load.buf, (None, None))
        if kind == 'buf':
            base, disp = 'rsp', base + disp
        elif kind != 'reg' or self.var_ty[load.buf] != 'bytes':
            raise HLErr(f"{self.src}: line {line}: `vpaddd` needs a buffer in the frame or a buffer pointer in a register")
        if not -(1 << 31) <= disp < (1 << 31):
            raise HLErr(f"{self.src}: line {line}: `vpaddd` displacement {disp} exceeds signed 32 bits")
        off = f' - {-disp}' if disp < 0 else f' + {disp}'
        self.emit(line, f'vpaddd {dst}, {self.var_loc[v.name][1]}, [{base} + {self.var_loc[idx.name][1]}{off}]')

    def _eval_vec(self, e, dst, ty, s_idx=0):
        line = getattr(e, "line", 0)
        if isinstance(e, Var):
            vty = self.var_ty.get(e.name)
            if vty is not None and vty != ty:
                raise HLErr(
                    f"{self.src}: line {line}: vector width mismatch: `{e.name}` has type `{vty}` "
                    f"where `{ty}` is required (128-bit `u32x4` and 512-bit `u32x16` cannot be mixed)"
                )
            self._load_var(line, e.name, dst)
            return
        if isinstance(e, IndexLoad):
            if e.width != ty:
                raise HLErr(f"{self.src}: line {line}: vector width mismatch: the load reads `{e.width}` "
                            f"where `{ty}` is required (write `buffer.{ty}(byte_offset)` to load that width)")
            if ty == "u32x16" and self.arch != "x86_64":
                raise HLErr(f"{self.src}: line {line}: `u32x16` (512-bit AVX-512) is only supported on `x86_64`; use `u32x4` on `arm64`")
            with self._emit_addr_held(line, e.buf, e.idx, align_req=(16 if ty == "u32x4" else 1)) as (base, disp):
                if ty == "u32x4":
                    if self.arch == "x86_64":
                        d_str = f" + {disp}" if disp else ""
                        self.emit(line, f"vmovdqu {dst}, [{base}{d_str}]")
                    else:
                        self.emit(line, f"ldr q{dst[1:]}, [{base}, {disp}]")
                else:
                    d_str = f" + {disp}" if disp else ""
                    self.emit(line, f"vmovdqu32 {dst}, [{base}{d_str}]")
            return
        if isinstance(e, BinOp):
            if e.op in (">>", "<<"):
                if not isinstance(e.right, Num):
                    raise HLErr(f"{self.src}: line {line}: vector shift `{e.op}` requires a constant shift count in 0..31")
                k = e.right.val
                if not (0 <= k < 32):
                    raise HLErr(f"{self.src}: line {line}: vector shift count `{k}` must be in 0..31")
                if ty != "u32x4":
                    raise HLErr(f"{self.src}: line {line}: vector shift `{e.op}` is supported on `u32x4` (not `{ty}`)")
                if isinstance(e.left, Var) and e.left.name in self.var_loc and self.var_loc[e.left.name][0] == "reg":
                    sr = self.var_loc[e.left.name][1]
                else:
                    self._eval_vec(e.left, dst, ty, s_idx)
                    sr = dst
                if k == 0:
                    if dst != sr:
                        if self.arch == "x86_64":
                            self.emit(line, f"vmovdqa {dst}, {sr}")
                        else:
                            self.emit(line, f"orr {dst}.16b, {sr}.16b, {sr}.16b")
                    return
                if self.arch == "x86_64":
                    mn = "vpsrld" if e.op == ">>" else "vpslld"
                    self.emit(line, f"{mn} {dst}, {sr}, {k}")
                else:
                    mn = "ushr" if e.op == ">>" else "shl"
                    self.emit(line, f"{mn} {dst}.4s, {sr}.4s, {k}")
                return
            def _emit_vec_binop(lr, rr):
                if e.op == "+":
                    raise HLErr(
                        f"{self.src}: line {line}: vector addition wraps per lane; write `+%` instead of `+`"
                    )
                if ty == "u32x16":
                    if e.op == "+%":
                        self.emit(line, f"vpaddd {dst}, {lr}, {rr}")
                    elif e.op == "^":
                        self.emit(line, f"vpxord {dst}, {lr}, {rr}")
                    else:
                        raise HLErr(f"{self.src}: line {line}: unsupported u32x16 op `{e.op}`")
                elif self.arch == "x86_64":
                    xor_mn = "vpxord" if "avx512" in self.needs else "vpxor"
                    op_map = {"+%": "vpaddd", "^": xor_mn, "&": "vpand", "|": "vpor"}
                    if e.op not in op_map:
                        raise HLErr(f"{self.src}: line {line}: unsupported u32x4 op `{e.op}`")
                    self.emit(line, f"{op_map[e.op]} {dst}, {lr}, {rr}")
                else:
                    if e.op == "+%":
                        self.emit(line, f"add {dst}.4s, {lr}.4s, {rr}.4s")
                    elif e.op == "^":
                        self.emit(line, f"eor {dst}.16b, {lr}.16b, {rr}.16b")
                    elif e.op == "&":
                        self.emit(line, f"and {dst}.16b, {lr}.16b, {rr}.16b")
                    elif e.op == "|":
                        self.emit(line, f"orr {dst}.16b, {lr}.16b, {rr}.16b")
                    else:
                        raise HLErr(f"{self.src}: line {line}: unsupported u32x4 op `{e.op}`")

            # Use `dst` directly for a compound operand when safe (saving 1 scratch register),
            # and protect it in `_vec_scratch_held` if `dst` itself is a scratch register!
            if not isinstance(e.left, Var) and not self._vec_expr_uses_reg(e.right, dst):
                self._eval_vec(e.left, dst, ty, s_idx)
                with self._protect_vec(dst) if dst in self._vec_scratch_pool(ty) else contextlib.nullcontext():
                    with self._hold_vec_expr(e.right, ty, line) as rr:
                        _emit_vec_binop(dst, rr)
            elif not isinstance(e.right, Var) and not self._vec_expr_uses_reg(e.left, dst):
                self._eval_vec(e.right, dst, ty, s_idx)
                with self._protect_vec(dst) if dst in self._vec_scratch_pool(ty) else contextlib.nullcontext():
                    with self._hold_vec_expr(e.left, ty, line) as lr:
                        _emit_vec_binop(lr, dst)
            else:
                with self._hold_vec_expr(e.left, ty, line) as lr:
                    with self._hold_vec_expr(e.right, ty, line) as rr:
                        _emit_vec_binop(lr, rr)
            return
        if isinstance(e, Call):
            nm, args = e.name, e.args
            if self._own_fn(nm):
                raise HLErr(f"{self.src}: line {line}: `{nm}` is a function: its call gives a number, and a `{ty}` is needed here")
            if nm in ("load_u32x4", "load_u32x16"):
                if len(args) != 2 or not isinstance(args[0], Var):
                    raise HLErr(f"{self.src}: line {line}: `{nm}` takes a buffer name and a byte offset")
                self._eval_vec(IndexLoad(args[0].name, args[1], nm[5:], line), dst, ty, s_idx)
                return
            if nm in _VEC16_INTRINSICS and ty != "u32x16":
                raise HLErr(f"{self.src}: line {line}: vector width mismatch: `{nm}` gives `u32x16`, not `{ty}`")
            if nm == "zeros_u32x16":
                if self.arch != "x86_64":
                    raise HLErr(f"{self.src}: line {line}: `zeros_u32x16` (AVX-512) is only supported on `x86_64`")
                self.emit(line, f"vpxord {dst}, {dst}, {dst}")
                return
            if nm == "broadcast_u32x16":
                if self.arch != "x86_64":
                    raise HLErr(f"{self.src}: line {line}: `broadcast_u32x16` (AVX-512) is only supported on `x86_64`")
                if len(args) != 1:
                    raise HLErr(f"{self.src}: line {line}: `broadcast_u32x16(val)` takes 1 scalar argument")
                a0 = args[0]
                if isinstance(a0, IndexLoad) and a0.width == "u32":
                    with self._emit_addr_held(line, a0.buf, a0.idx) as (base, disp):
                        d_str = f" + {disp}" if disp else ""
                        self.emit(line, f"vpbroadcastd {dst}, dword ptr [{base}{d_str}]")
                else:
                    with self._hold_expr(a0) as sr:
                        self.emit(line, f"vpbroadcastd {dst}, {X86_REG32[sr]}")
                return
            if nm == "vpaddd":
                self._indexed_add(line, dst, args)
                return
            if nm == "u64_to_vec":
                if len(args) != 1:
                    raise HLErr(f"{self.src}: line {line}: `u64_to_vec(x)` takes 1 scalar u64 argument")
                if ty != "u32x4":
                    raise HLErr(f"{self.src}: line {line}: `u64_to_vec` produces a 128-bit `u32x4` vector, not `{ty}`")
                with self._hold_expr(args[0], why="scalar operand of `u64_to_vec`") as sr:
                    if self.arch == "x86_64":
                        self.emit(line, f"vmovq {dst}, {sr}")
                    else:
                        self.emit(line, f"fmov d{dst[1:]}, {sr}")
                return
            if nm == "rev32_16":
                if self.arch != "arm64":
                    raise HLErr(f"{self.src}: line {line}: `rev32_16` (`rev32.8h`) is `arm64` NEON only")
                if ty != "u32x4" or len(args) != 1:
                    raise HLErr(f"{self.src}: line {line}: `rev32_16(v)` takes 1 `u32x4` argument")
                with self._hold_vec_expr(args[0], ty, line) as sr:
                    self.emit(line, f"rev32 {dst}.8h, {sr}.8h")
                return
            if nm == "vprord":
                if self.arch != "x86_64":
                    raise HLErr(f"{self.src}: line {line}: `vprord` (AVX-512) is `x86_64` only")
                if len(args) != 2 or not isinstance(args[1], Num) or not (0 <= args[1].val < 32):
                    raise HLErr(f"{self.src}: line {line}: `vprord(v, k)` requires a constant shift `0 <= k < 32`")
                with self._hold_vec_expr(args[0], ty, line) as sr:
                    self.emit(line, f"vprord {dst}, {sr}, {args[1].val}")
                return
            if nm in ("shl32", "shr32"):
                op = "<<" if nm == "shl32" else ">>"
                if len(args) != 2:
                    raise HLErr(f"{self.src}: line {line}: `{nm}(vec, imm)` takes 2 arguments")
                self._eval_vec(BinOp(op, args[0], args[1], line), dst, ty, s_idx)
                return
            if nm == "shufi32x4":
                if self.arch != "x86_64":
                    raise HLErr(f"{self.src}: line {line}: `shufi32x4` (AVX-512) is only supported on `x86_64`")
                imm = args[-1].val
                with self._hold_vec_expr(args[0], ty, line) as a:
                    if len(args) == 3:
                        with self._hold_vec_expr(args[1], ty, line) as b:
                            self.emit(line, f"vshufi32x4 {dst}, {a}, {b}, {imm}")
                    else:
                        self.emit(line, f"vshufi32x4 {dst}, {a}, {a}, {imm}")
                return
            if nm == "shuf32":
                if self.arch != "x86_64":
                    raise HLErr(
                        f"{self.src}: line {line}: `shuf32` (`vpshufd`) is x86-64 only; on `arm64` use 1-instruction "
                        f"NEON ops directly (`ext4`/`ext8`/`ext12` for lane rotations, `unpacklo32`/`unpackhi32`, "
                        f"`unpacklo64`/`unpackhi64`, `uzp1_32`/`uzp2_32`)"
                    )
                if ty != "u32x4":
                    raise HLErr(
                        f"{self.src}: line {line}: `shuf32` operates on 128-bit `u32x4` vectors, not `{ty}` "
                        f"(for 512-bit AVX-512 `u32x16` use lane-wise ops, `unpacklo32`/`unpackhi32`/`unpacklo64`/`unpackhi64`, or `shufi32x4`)"
                    )
                if len(args) != 2 or not isinstance(args[1], Num):
                    raise HLErr(f"{self.src}: line {line}: `shuf32(vec, imm)` requires a constant 8-bit lane mask")
                imm = args[1].val & 0xFF
                with self._hold_vec_expr(args[0], ty, line) as a:
                    self.emit(line, f"vpshufd {dst}, {a}, {imm}")
                return
            if nm == "shufps":
                if self.arch != "x86_64":
                    raise HLErr(f"{self.src}: line {line}: `shufps` is x86-64 only; on `arm64` use `unpacklo32`/`unpackhi32`/`unpacklo64`/`unpackhi64`/`uzp1_32`/`uzp2_32`/`ext4`/`ext8`/`ext12`")
                if ty != "u32x4":
                    raise HLErr(
                        f"{self.src}: line {line}: `shufps` operates on 128-bit `u32x4` vectors, not `{ty}` "
                        f"(for 512-bit AVX-512 `u32x16` use `unpacklo32`/`unpackhi32`/`unpacklo64`/`unpackhi64` or `shufi32x4`)"
                    )
                imm = args[2].val
                with self._hold_vec_expr(args[0], ty, line) as a:
                    with self._hold_vec_expr(args[1], ty, line) as b:
                        self.emit(line, f"vshufps {dst}, {a}, {b}, {imm}")
                return
            if nm == "blend32":
                if self.arch != "x86_64":
                    raise HLErr(f"{self.src}: line {line}: `blend32` is x86-64 only; on `arm64` use `unpacklo32`/`unpackhi32`/`unpacklo64`/`unpackhi64`/`uzp1_32`/`uzp2_32`/`ext4`/`ext8`/`ext12`")
                if ty != "u32x4":
                    raise HLErr(
                        f"{self.src}: line {line}: `blend32` operates on 128-bit `u32x4` vectors, not `{ty}` "
                        f"(for 512-bit AVX-512 `u32x16` use `unpacklo32`/`unpackhi32`/`unpacklo64`/`unpackhi64` or `shufi32x4`)"
                    )
                imm = args[2].val
                with self._hold_vec_expr(args[0], ty, line) as a:
                    with self._hold_vec_expr(args[1], ty, line) as b:
                        self.emit(line, f"vpblendd {dst}, {a}, {b}, {imm}")
                return
            if nm in ("uzp1_32", "uzp2_32"):
                if ty != "u32x4":
                    raise HLErr(
                        f"{self.src}: line {line}: `{nm}` operates on 128-bit `u32x4` vectors, not `{ty}` "
                        f"(for 512-bit AVX-512 `u32x16` use `unpacklo32`/`unpackhi32`/`unpacklo64`/`unpackhi64` or `shufi32x4`)"
                    )
                with self._hold_vec_expr(args[0], ty, line) as a:
                    with self._hold_vec_expr(args[1], ty, line) as b:
                        if self.arch == "arm64":
                            mn = "uzp1" if nm == "uzp1_32" else "uzp2"
                            self.emit(line, f"{mn} {dst}.4s, {a}.4s, {b}.4s")
                        else:
                            imm = 136 if nm == "uzp1_32" else 221
                            self.emit(line, f"vshufps {dst}, {a}, {b}, {imm}")
                return
            if nm in ("ext4", "ext8", "ext12"):
                if ty != "u32x4":
                    raise HLErr(
                        f"{self.src}: line {line}: `{nm}` operates on 128-bit `u32x4` vectors, not `{ty}` "
                        f"(for 512-bit AVX-512 `u32x16` use `unpacklo32`/`unpackhi32`/`unpacklo64`/`unpackhi64` or `shufi32x4`)"
                    )
                k = int(nm[3:])
                with self._hold_vec_expr(args[0], ty, line) as a:
                    with self._hold_vec_expr(args[1], ty, line) as b:
                        if self.arch == "arm64":
                            self.emit(line, f"ext {dst}.16b, {a}.16b, {b}.16b, {k}")
                        else:
                            self.emit(line, f"vpalignr {dst}, {b}, {a}, {k}")
                return
            if nm in ("unpacklo32", "unpackhi32", "unpacklo64", "unpackhi64"):
                with self._hold_vec_expr(args[0], ty, line) as a:
                    with self._hold_vec_expr(args[1], ty, line) as b:
                        if self.arch == "arm64":
                            mn, suf = {
                                "unpacklo32": ("zip1", "4s"), "unpackhi32": ("zip2", "4s"),
                                "unpacklo64": ("zip1", "2d"), "unpackhi64": ("zip2", "2d"),
                            }[nm]
                            self.emit(line, f"{mn} {dst}.{suf}, {a}.{suf}, {b}.{suf}")
                        elif nm == "unpackhi64" and ty == "u32x4":
                            # `x86.tab` has `vshufps xmm` (`0xEE` = lanes(a.2, a.3, b.2, b.3)); `vpunpckhqdq` is ZMM-only.
                            self.emit(line, f"vshufps {dst}, {a}, {b}, 238")
                        else:
                            mn = {"unpacklo32": "vpunpckldq", "unpackhi32": "vpunpckhdq",
                                  "unpacklo64": "vpunpcklqdq", "unpackhi64": "vpunpckhqdq"}[nm]
                            self.emit(line, f"{mn} {dst}, {a}, {b}")
                return
            if nm in _IN_PLACE_VEC4:
                raise HLErr(self._in_place_vec_rule(line, nm))
            raise HLErr(
                f"{self.src}: line {line}: unknown vector intrinsic `{nm}` "
                f"(portable 1-to-1 u32x4 ops: `u64_to_vec(x)`, `v >> k`, `v << k`, "
                f"`unpacklo32`/`unpackhi32`/`unpacklo64`/`unpackhi64`, `uzp1_32`/`uzp2_32`, `ext4`/`ext8`/`ext12`; "
                f"x86-64 only: `vpaddd(v, buf.u32x16(i + k))`, `vprord(v,k)`, `shuf32(v,imm)`, `shufps`, `blend32`; "
                f"arm64 only: `rev32_16(v)`, `x := sha256h(x, y, wk)`, `x := sha256h2(x, y, wk)`, `x := sha256su0(x, y)`, "
                f"`x := sha256su1(x, y, z)`; for `rotr32`/`rotl32`/`pack_u64x2`/`const_u32x4` import `std/vec.ode` via `--store std`)"
            )
        raise HLErr(f"{self.src}: line {line}: unsupported vector expression")

    # -- Automatic `place { ... }` Fact Substitution & Outer-Context Inheritance --
    def _bind_reg(self, regs, reg):
        regs[reg] = self._place_name(reg)
        return regs[reg]

    @staticmethod
    def _reg_bindings(regs):
        return [f'name {name} = {reg}' for reg, name in regs.items() if name != reg]

    def _subst_spec_vars(self, expr_str, line, used_slots, regs):
        """Substitute High-Level Ode local variable names (including `name$k`) with allocated registers or `slot` symbols."""
        def repl(m):
            tok = m.group(0)
            # Contract `bytes` regions and unmodified parameters ALWAYS keep their contract names in `place`!
            if tok in self.param_set and (
                self.param_types.get(tok) == "bytes"
                or tok not in self.fn_written_vars
            ):
                return tok
            if tok in self.const_vals:
                return str(self.const_vals[tok])
            if tok in self.var_loc:
                if self.var_loc[tok][0] == "reg":
                    return self._bind_reg(regs, self.var_loc[tok][1])
                if self.var_loc[tok][0] == "spill":
                    vty = self.var_ty.get(tok, "u64")
                    if vty in SCALAR_LOCAL_TYPES:
                        used_slots.add(tok)
                        return self._slot_sym(tok)
                    base_tok = re.sub(r"\$\d+$", "", tok)
                    raise HLErr(
                        f"{self.src}: line {line}: vector `stack var {base_tok}: {vty}` cannot be named directly "
                        f"in scalar `invariant`/`decreases`/`join invariant` clauses"
                    )
            return tok
        return _SPEC_VAR.sub(repl, expr_str)

    def _emit_loop_place(self, line, loop_written, maintains, writes, decreases, extra_facts=(), outer_vars=(), clobbered_regs=()):
        """Emit automatic `place { ... }` inheriting all invariant outer facts + user clauses + scalar stack slots."""
        place_lines = []
        place_facts = []
        seen = set()
        used_slots = set()
        regs = {}

        def subst(expr):
            return self._subst_spec_vars(expr, line, used_slots, regs)

        def add_fact(s, origin="fact", human=None):
            s = s.strip()
            if s and s not in seen:
                seen.add(s)
                place_lines.append(f"fact {s}")
                place_facts.append((origin, (human if human is not None else s).strip()))

        # 1. Copied parameters unmodified in the loop are preserved directly as `Lin.var entry_reg` by `keep`
        #    (do NOT emit `fact cs == param`, which would strip `cs` from `keep`!).

        # 2. Inherit all active dominating outer facts mentioning only unchanged variables whose
        #    registers or 8-byte stack slots are still live (expanding dead pure immutable `let` aliases lazily so facts like
        #    `let hlen := ihl << 2; if hlen > n { return 0 }` survive as `(ihl * 4) <= n` after `hlen` is recycled)!
        loop_written_regs = {
            self.var_loc[v][1] for v in loop_written if v in self.var_loc and self.var_loc[v][0] == "reg"
        } | set(clobbered_regs)
        loop_written_sp_offs = {
            self.var_loc[v][1] for v in loop_written
            if v in self.var_loc and self.var_loc[v][0] == "spill" and self.var_ty.get(v, "u64") in SCALAR_LOCAL_TYPES
        }
        for fact_s, fvars in self.active_facts:
            cur_s, cur_v = fact_s, set(fvars)
            ok = True
            for _step in range(5):
                if cur_v & loop_written:
                    ok = False
                    break
                dead = []
                for v in cur_v:
                    if v in self.param_set and (self.param_types.get(v) == "bytes" or v not in self.fn_written_vars):
                        continue
                    loc = self.var_loc.get(v)
                    if loc is None:
                        dead.append(v)
                    elif loc[0] == "reg":
                        if self.reg_owner.get(loc[1]) != v or loc[1] in loop_written_regs:
                            dead.append(v)
                    elif loc[0] == "spill" and self.var_ty.get(v, "u64") in SCALAR_LOCAL_TYPES:
                        if self.slot_owner.get(loc[1]) != v or loc[1] in loop_written_sp_offs:
                            dead.append(v)
                    else:
                        dead.append(v)
                if not dead:
                    break
                expanded_any = False
                for v in dead:
                    alias = self.pure_aliases.get(v)
                    if alias is None or (alias[1] & loop_written):
                        ok = False
                        break
                    cur_s = _subst_spec_var(cur_s, v, f"({alias[0]})")
                    cur_v.discard(v)
                    cur_v |= alias[1]
                    expanded_any = True
                if not ok or not expanded_any:
                    break
            else:
                ok = False
            if ok and not (cur_v & loop_written):
                # Skip tautologies like `(ihl * 4) == (ihl * 4)` after self-alias expansion, and never emit
                # inherited inequalities/arithmetic wrapping a `spec fn` call (Core.lean permits calls only as bare sides of `==`).
                m_eq = re.fullmatch(r"\s*(.+?)\s*==\s*(.+?)\s*", cur_s)
                has_call = bool(re.search(r"\b[A-Za-z_]\w*\s*\(", cur_s))
                call_ok = True
                if has_call:
                    if not m_eq:
                        call_ok = False
                    else:
                        for side in (m_eq.group(1).strip(), m_eq.group(2).strip()):
                            s_un = side[1:-1].strip() if (side.startswith("(") and side.endswith(")")) else side
                            if re.search(r"\b[A-Za-z_]\w*\s*\(", s_un) and not re.fullmatch(r"[A-Za-z_][\w.]*\([^()]*\)", s_un):
                                call_ok = False
                if call_ok and not (m_eq and m_eq.group(1).strip("()") == m_eq.group(2).strip("()")):
                    add_fact(subst(cur_s), origin="inherited", human=cur_s)

        # 3. Automatic `u8`/`u16`/`u32` range bounds for loop-carried outer bounded variables AND
        #    declared `u8`/`u16`/`u32` locals named in a `join invariant` (`is_join`), so narrowing
        #    types like `var v: trace u8` keep `0 <= v <= 255` across `join` without repeating it.
        is_join = (decreases is None)
        if is_join:
            join_mentioned = set()
            for mf in maintains:
                join_mentioned |= self._spec_fact_vars(mf)
            type_bound_vars = sorted(outer_vars & join_mentioned)
        else:
            type_bound_vars = sorted(loop_written & outer_vars)
        for v in type_bound_vars:
            vty = self.var_ty.get(v)
            ub = SCALAR_INT_TYPES.get(vty)
            if ub is not None:
                loc = self.var_loc.get(v)
                if loc and loc[0] == "reg" and (not is_join or self.reg_owner.get(loc[1]) == v):
                    r = self._bind_reg(regs, loc[1])
                    add_fact(f"0 <= {r}", origin="type_bound", human=f"0 <= {v}")
                    add_fact(f"{r} <= {ub - 1}", origin="type_bound", human=f"{v} <= {ub - 1}")
                elif loc and loc[0] == "spill" and (not is_join or self.slot_owner.get(loc[1]) == v):
                    sn = self._slot_sym(v)
                    used_slots.add(v)
                    add_fact(f"0 <= {sn}", origin="type_bound", human=f"0 <= {v}")
                    add_fact(f"{sn} <= {ub - 1}", origin="type_bound", human=f"{v} <= {ub - 1}")

        # 4. Extra structural loop facts (e.g., `for i in lo..hi` bounds)
        for ef in extra_facts:
            add_fact(subst(ef), origin="for_bound", human=ef)

        # 5. User `maintains` clauses (split top-level `&&` ONLY at paren depth 0 outside `if ... then`;
        # give crisp diagnostics on top-level `||` and top-level `!=`)
        def _split_top_level_and(s):
            parts, cur = [], []
            depth = 0
            if_depth = 0
            i = 0
            n = len(s)
            while i < n:
                ch = s[i]
                if ch == "(":
                    depth += 1
                    cur.append(ch); i += 1
                elif ch == ")":
                    depth = max(0, depth - 1)
                    cur.append(ch); i += 1
                elif s[i:i+2] == "&&" and depth == 0 and if_depth == 0:
                    parts.append("".join(cur).strip())
                    cur = []; i += 2
                else:
                    if ch.isalpha() or ch == "_":
                        j = i
                        while j < n and (s[j].isalnum() or s[j] == "_"):
                            j += 1
                        w = s[i:j]
                        if w == "if":
                            if_depth += 1
                        elif w == "then" and if_depth > 0:
                            if_depth -= 1
                        cur.append(w); i = j
                    else:
                        cur.append(ch); i += 1
            tail = "".join(cur).strip()
            if tail:
                parts.append(tail)
            return parts

        def _has_top_level_op(s, op):
            depth = 0
            if_depth = 0
            i, n = 0, len(s)
            while i < n:
                ch = s[i]
                if ch == "(":
                    depth += 1; i += 1
                elif ch == ")":
                    depth = max(0, depth - 1); i += 1
                elif s[i:i+len(op)] == op and depth == 0 and if_depth == 0:
                    return True
                elif ch.isalpha() or ch == "_":
                    j = i
                    while j < n and (s[j].isalnum() or s[j] == "_"):
                        j += 1
                    w = s[i:j]
                    if w == "if":
                        if_depth += 1
                    elif w == "then" and if_depth > 0:
                        if_depth -= 1
                    i = j
                else:
                    i += 1
            return False

        def _has_top_level_single_eq(s):
            depth = 0
            if_depth = 0
            i, n = 0, len(s)
            while i < n:
                ch = s[i]
                if ch == "(":
                    depth += 1; i += 1
                elif ch == ")":
                    depth = max(0, depth - 1); i += 1
                elif ch == "=" and depth == 0 and if_depth == 0:
                    prev = s[i - 1] if i > 0 else ""
                    nxt = s[i + 1] if i + 1 < n else ""
                    if prev not in ("=", "!", "<", ">") and nxt != "=":
                        return True
                    i += 2 if nxt == "=" else 1
                elif ch.isalpha() or ch == "_":
                    j = i
                    while j < n and (s[j].isalnum() or s[j] == "_"):
                        j += 1
                    w = s[i:j]
                    if w == "if":
                        if_depth += 1
                    elif w == "then" and if_depth > 0:
                        if_depth -= 1
                    i = j
                else:
                    i += 1
            return False

        user_parts = []
        for mf in maintains:
            m_run = re.match(r"\s*([A-Za-z_]\w*)\s*\[[^\]]*\.\.[^\]]*\]\s*==?(?!=)", mf)
            if m_run:
                raise HLErr(
                    f"{self.src}: line {line}: `invariant` prefix syntax mismatch (`{mf.strip()}`): "
                    f"write `invariant {m_run.group(1)}[0..j] == f(args)[0..j]`"
                )
            if _has_top_level_op(mf, "||"):
                raise HLErr(
                    f"{self.src}: line {line}: `invariant` cannot use disjunction `||` (`{mf.strip()}`); "
                    f"invariants accept conjunctions of `==` and linear bounds (for adjacent integers like `x == 0 || x == 1` write `0 <= x, x <= 1`; "
                    f"otherwise express the case split via a `spec fn` equality or separate helper boundary)"
                )
            for part in _split_top_level_and(mf):
                if not part:
                    continue
                if _has_top_level_op(part, "!="):
                    raise HLErr(
                        f"{self.src}: line {line}: `invariant` cannot state `!=` (`{part}`); "
                        f"for 0/1 flags write `== 0` (instead of `!= 1`) or `>= 1` (instead of `!= 0`); "
                        f"`invariant` accepts `==`, `<=`, `<`, `>=`, `>` (and `join`/loops already inherit `!=` facts automatically from earlier `if x == c {{ return ... }}` guards)"
                    )
                if _has_top_level_single_eq(part):
                    raise HLErr(
                        f"{self.src}: line {line}: `invariant` uses `==` for equality, not single `=` (`{part}`)"
                    )
                sub_part = subst(part)
                self._validate_spec_expr("maintains", part, sub_part, line)
                add_fact(sub_part, origin="maintains", human=part)
                user_parts.append(part)

        # 6. Output-prefix range clauses lowered from Ode 2.0 `invariant out[0..i] == ...`
        for buf_nm, mode, idx_s, rhs_s in writes:
            idx_r = subst(idx_s)
            rhs_r = subst(rhs_s).strip()
            self._validate_spec_expr("writes", idx_s, idx_r, line)
            self._validate_spec_expr("writes", rhs_s, rhs_r, line)
            if mode == "prefix":
                place_lines.append(f"wrote {buf_nm}[.. {idx_r}] = {rhs_r}")
            else:
                place_lines.append(f"wrote {buf_nm}[{idx_r} ..] = {rhs_r}")

        # 7. Termination measure & loop-invariant `keep` for named registers unchanged by the loop
        #    (`prove.py` strips any `name R = R` register out of `keep` unless `keep R` is listed,
        #    which otherwise wipes loop-invariant `let` values like `let init_r := helper(...)`!).
        if decreases is not None:
            dec_r = subst(decreases)
            self._validate_spec_expr("decreases", decreases, dec_r, line)
            place_lines.append(f"decreases {dec_r}")
            inv_keep = sorted(
                r for r in regs
                if r not in loop_written_regs
                and self.reg_owner.get(r) in (self.defined_vars | self.param_set)
                and self.reg_owner.get(r) not in loop_written
            )
            if inv_keep:
                place_lines.insert(0, "keep " + " ".join(inv_keep))

        # 8. Scalar 8-byte stack slots, named at a place as registers are (`slot` / `keep_slot`):
        #    - At a `while`/`for` loop: a slot the loop writes is named, and takes a fresh value at the
        #      place (so a `stack var` may change from one iteration to the next); a slot the loop
        #      leaves alone and a clause names is named and kept (`keep_slot`).
        #    - At a `join`: every scalar slot in use is named. Which of them hold the same value on every
        #      path into the `join` is for the prover to find, as it finds the registers a `join`
        #      keeps: it keeps each named slot (`keep_slot`) until the verifier refuses that one.
        slot_header = self._reg_bindings(regs)
        keep_slot_offs = []
        emitted_slot_offs = set()
        for sp_off, v in sorted(self.slot_owner.items()):    # (only scalar `u64`/`u8` slots have an owner)
            eoff = self._stack_entry_off(sp_off)
            sname = self._slot_sym(v)
            if is_join or v in loop_written or sp_off in loop_written_sp_offs:
                slot_header.append(f"slot {sname} = {eoff}")
                emitted_slot_offs.add(eoff)
            elif v in used_slots:
                slot_header.append(f"slot {sname} = {eoff}")
                keep_slot_offs.append(eoff)
                emitted_slot_offs.add(eoff)
        for v in sorted(used_slots):
            loc = self.var_loc.get(v)
            if loc and loc[0] == "spill" and self.var_ty.get(v, "u64") in SCALAR_LOCAL_TYPES:
                eoff = self._stack_entry_off(loc[1])
                if eoff not in emitted_slot_offs:
                    slot_header.append(f"slot {self._slot_sym(v)} = {eoff}")
                    emitted_slot_offs.add(eoff)
        if keep_slot_offs:
            slot_header.append("keep_slot " + " ".join(str(o) for o in sorted(set(keep_slot_offs))))
        keep_vec_regs = sorted(
            r for r, v in self.reg_owner.items()
            if self.var_ty.get(v) in ("u32x4", "u32x16")
            and v not in loop_written
            and r not in loop_written_regs
        )
        if keep_vec_regs:
            slot_header.append("keep_vec " + " ".join(keep_vec_regs))
        if slot_header:
            place_lines = slot_header + place_lines

        cur_user_set = set(user_parts)
        cur_obligations = {pl for pl in place_lines if pl.startswith(("fact ", "wrote "))}
        if self._last_place is not None:
            prev = self._last_place
            if (
                prev["is_join"]
                and not is_join
                and prev["user_parts"].issubset(cur_user_set)
                and prev["obligations"].issubset(cur_obligations)
            ):
                # Redundant `join invariant` immediately preceding a loop header at the exact same PC
                # whose user clauses and lowered fact/write obligations are already covered by the
                # loop place: absorb into the single loop place.
                del self.out_lines[prev["start"]:prev["end"]]
                self.joins_meta.pop()
            else:
                prev_kind = "join invariant" if prev["is_join"] else "loop invariant"
                cur_kind = "join invariant" if is_join else "loop invariant"
                extra = sorted(prev["user_parts"] - cur_user_set)
                extra_note = f" (facts only in first place: {', '.join(extra[:3])})" if extra else ""
                raise HLErr(
                    f"{self.src}: line {line}: two proof places at the same instruction "
                    f"({prev_kind} on line {prev['line']}, {cur_kind} on line {line}){extra_note}; "
                    f"fold entry/back-edge facts into one loop invariant or omit the redundant join"
                )

        p_start = len(self.out_lines)
        self.out_lines.append((line, "place {"))
        for pl in place_lines:
            self.out_lines.append((line, f"    {pl}"))
        self.out_lines.append((line, "}"))
        p_end = len(self.out_lines)
        self._last_place = {
            "line": line,
            "is_join": is_join,
            "start": p_start,
            "end": p_end,
            "user_parts": cur_user_set,
            "obligations": cur_obligations,
        }
        return user_parts, place_facts

    def _spec_fact_vars(self, s):
        known = self.defined_vars | self.param_set
        return {tok for tok in _SPEC_VAR.findall(s) if tok in known}

    # -- Statement Lowering --
    def _call_ret_facts(self, dst_name, expr):
        """Keep a callee's result interval and equation at proof places."""
        if not isinstance(expr, Call) or expr.name not in self.callee_ret_specs:
            return []
        c_params, ret_expr, (lo, hi) = self.callee_ret_specs[expr.name]
        if len(expr.args) != len(c_params):
            return []
        out = []
        if hi is not None:
            out.append((f"{dst_name} < {hi}", {dst_name}))
        if lo:
            out.append((f"{dst_name} >= {lo}", {dst_name}))
        if ret_expr is None:
            return out
        sub_map = {}
        arg_vars = set()
        for cp, ae in zip(c_params, expr.args):
            if isinstance(ae, Var) and ae.name in self.param_set and self.param_types.get(ae.name) == "bytes":
                if ae.name in self.written_bufs:
                    return out
                sub_map[cp] = ae.name
                arg_vars.add(ae.name)
            else:
                ps = _pure_to_spec(ae, self.ro_dyn_bytes)
                if ps is None or (ps[1] & self.written_bufs):
                    return out
                sub_map[cp] = ps[0]
                arg_vars |= ps[1]
        sub_ret = _SPEC_VAR.sub(lambda m: sub_map.get(m[0], m[0]), ret_expr)
        out.append((f"{dst_name} == {sub_ret}", {dst_name} | arg_vars))
        return out

    def _validate_spec_expr(self, clause_kind, raw_expr, subst_expr, line):
        """Parse a substituted specification expression at its real `.ode` line so syntax errors
        (like `<<`, `>>`, single `=`) report the actual file/line and an actionable operator hint."""
        raw_s = raw_expr.strip()
        try:
            p = _ode_spec.Parser(subst_expr)
            p.expr()
            if p.t[p.i][0] != "end":
                bad = p.t[p.i][1]
                raise _ode_spec.Err(f"unexpected token {bad!r}")
        except _ode_spec.Err as ex:
            msg = re.sub(r"^line \d+:\s*", "", str(ex))
            hint = ""
            if "<<" in raw_s or ">>" in raw_s:
                hint = (
                    "; bitwise shifts `<<`/`>>` are not integer-specification operators — "
                    "multiply or divide by a power of two (for example `* 2`, `/ 256`, or a recursive `def`)"
                )
            elif re.search(r"\.u(?:32|64|32x4|32x16)\s*\(", raw_s):
                hint = (
                    "; `.u32(...)`/`.u64(...)` are code memory accessors, not specification syntax — "
                    "load the word into a scalar local in code and relate that local in `invariant`"
                )
            elif re.search(r"(?<![=!<>])=(?!=)", raw_s):
                hint = "; use `==` for equality inside specification expressions, not single `=`"
            raise HLErr(
                f"{self.src}: line {line}: invalid specification expression in `{clause_kind} {raw_s}` ({msg}){hint}"
            ) from None

    def lower_stmts(self, stmts):
        enclosing = self.active_place
        outer = self._vec_site
        for idx, st in enumerate(stmts):
            self._vec_site = id(st)
            if isinstance(st, JoinStmt) and idx and _stmts_always_exit([stmts[idx-1]]):
                raise HLErr(f"{self.src}: line {st.line}: no path to this join after a statement that always exits")
            self._lower_stmt(st)
            if isinstance(st, (ForStmt, WhileStmt)):
                # The loop replaces any preceding join in this block, even
                # when it absorbs that join at the same instruction.
                self.active_place = enclosing
            assert not self._live_temps, f"scratch-register leak after statement on line {getattr(st, 'line', 0)}: {self._live_temps}"
        self.active_place = enclosing
        self._vec_site = outer

    def _lower_stmt(self, st):
        if isinstance(st, BufStmt):
            return
        if isinstance(st, CheckStmt):
            check_lines = []
            seen = set()
            chk_slots, regs = set(), {}
            for mf in st.facts:
                s = self._subst_spec_vars(mf, st.line, chk_slots, regs).strip()
                if s and s not in seen:
                    self._validate_spec_expr("check", mf, s, st.line)
                    seen.add(s)
                    check_lines.append(f"fact {s}")
            if check_lines:
                slot_hdr = self._reg_bindings(regs)
                for v in sorted(chk_slots):
                    loc = self.var_loc.get(v)
                    if loc and loc[0] == "spill" and self.var_ty.get(v, "u64") in SCALAR_LOCAL_TYPES:
                        slot_hdr.append(f"slot {self._slot_sym(v)} = {self._stack_entry_off(loc[1])}")
                self.out_lines.append((st.line, "check {"))
                for cl in slot_hdr + check_lines:
                    self.out_lines.append((st.line, f"    {cl}"))
                self.out_lines.append((st.line, "}"))
            return
        if isinstance(st, LetStmt):
            ty = self.var_ty[st.name]
            kind, loc = self.var_loc[st.name]
            if st.expr is None:
                self.defined_vars.add(st.name)
                return
            if ty in ("u32x4", "u32x16"):
                dst = loc if kind == "reg" else self._vec_scratch(ty, st.line)
                self._eval_vec(st.expr, dst, ty)
                if kind == "spill":
                    self._store_var(st.line, st.name, dst)
            else:
                if kind == "reg":
                    self._eval_scalar(st.expr, loc)
                else:
                    with self._temp_reg(st.line) as tr:
                        self._eval_scalar(st.expr, tr)
                        self._store_var(st.line, st.name, tr)
                if not st.mutable:
                    pure = _pure_to_spec(st.expr, self.ro_dyn_bytes)
                    if pure is not None:
                        self.active_facts.append((f"{st.name} == {pure[0]}", {st.name} | pure[1]))
                        if st.name not in pure[1]:
                            self.pure_aliases[st.name] = pure
                for cf in self._call_ret_facts(st.name, st.expr):
                    self.active_facts.append(cf)
                    if not st.mutable and cf[0].startswith(f"{st.name} == "):
                        rhs_s = cf[0][len(st.name) + 4:]
                        rhs_vs = set(cf[1]) - {st.name}
                        if st.name not in rhs_vs and st.name not in self.pure_aliases:
                            self.pure_aliases[st.name] = (rhs_s, rhs_vs)
            self.defined_vars.add(st.name)
            if kind == "reg":
                self.reg_owner[loc] = st.name
            elif kind == "spill" and ty in SCALAR_LOCAL_TYPES:
                self.slot_owner[loc] = st.name
            return

        if isinstance(st, AssignStmt):
            if st.target not in self.var_loc:
                raise HLErr(f"{self.src}: line {st.line}: assignment to undeclared variable `{st.target}`")
            ty = self.var_ty[st.target]
            kind, loc = self.var_loc[st.target]
            if ty in ("u32x4", "u32x16"):
                dst = loc if kind == "reg" else self._vec_scratch(ty, st.line)
                if st.op == ":=" and isinstance(st.expr, Call) and st.expr.name in _IN_PLACE_VEC4 and not self._own_fn(st.expr.name):
                    self._emit_in_place_vec(st, dst, ty)
                elif st.op == ":=":
                    self._eval_vec(st.expr, dst, ty)
                else:
                    bop = st.op[:-1]
                    self._eval_vec(BinOp(bop, Var(st.target, st.line), st.expr, st.line), dst, ty)
                if kind == "reg":
                    self.reg_owner[loc] = st.target
                elif kind == "spill":
                    self._store_var(st.line, st.target, dst)
                return
            expr = st.expr if st.op == ":=" else BinOp(st.op[:-1], Var(st.target, st.line), st.expr, st.line)
            if kind == "reg":
                self._eval_scalar(expr, loc)
                self.reg_owner[loc] = st.target
            else:
                with self._temp_reg(st.line) as tr:
                    self._eval_scalar(expr, tr)
                    self._store_var(st.line, st.target, tr)
                if ty in SCALAR_LOCAL_TYPES:
                    self.slot_owner[loc] = st.target
            # Kill any active outer fact or pure alias mentioning the mutated variable so later `join`/`while` places stay sound.
            self.active_facts = [(fs, fv) for fs, fv in self.active_facts if st.target not in fv]
            self.pure_aliases = {k: v for k, v in self.pure_aliases.items() if k != st.target and st.target not in v[1]}
            if st.op == ":=":
                for cf in self._call_ret_facts(st.target, st.expr):
                    self.active_facts.append(cf)
            return

        if isinstance(st, StoreStmt):
            if st.width in ("u32x4", "u32x16"):
                if st.width == "u32x16" and self.arch != "x86_64":
                    raise HLErr(f"{self.src}: line {st.line}: `u32x16` store (AVX-512) is only supported on `x86_64`; use `u32x4` on `arm64`")
                with self._hold_vec_expr(st.expr, st.width, st.line) as vr:
                    with self._emit_addr_held(st.line, st.buf, st.idx, align_req=(16 if st.width == "u32x4" else 1)) as (base, disp):
                        if st.width == "u32x4":
                            if self.arch == "x86_64":
                                d_str = f" + {disp}" if disp else ""
                                self.emit(st.line, f"vmovdqu [{base}{d_str}], {vr}")
                            else:
                                self.emit(st.line, f"str q{vr[1:]}, [{base}, {disp}]")
                        else:
                            d_str = f" + {disp}" if disp else ""
                            self.emit(st.line, f"vmovdqu32 [{base}{d_str}], {vr}")
                self.active_facts = [(fs, fv) for fs, fv in self.active_facts if st.buf not in fv]
                self.pure_aliases = {k: v for k, v in self.pure_aliases.items() if st.buf not in v[1]}
                return
            # Fixed deterministic store order: evaluate value first, then address, then store.
            allow_sp = (self.arch != "arm64" or st.width == "u64")
            align_req = {"u32": 4, "u64": 8}.get(st.width, 1)
            with self._hold_expr(st.expr, why=f"value `{_expr_brief(st.expr)}` for store to `{st.buf}`") as val_r:
                with self._emit_addr_held(st.line, st.buf, st.idx, allow_sp=allow_sp, align_req=align_req) as (base, disp):
                    self._emit_scalar_store(st.line, st.width, base, disp, val_r)
            self.active_facts = [(fs, fv) for fs, fv in self.active_facts if st.buf not in fv]
            self.pure_aliases = {k: v for k, v in self.pure_aliases.items() if st.buf not in v[1]}
            return

        if isinstance(st, ExprStmt):
            c = st.expr
            if isinstance(c, Call) and self._own_fn(c.name):
                self._emit_call(c, dst=None)
                return
            if isinstance(c, Call) and c.name in ("store_u32x4", "store_u32x16"):
                w = "u32x4" if c.name == "store_u32x4" else "u32x16"
                self._lower_stmt(StoreStmt(c.args[0].name, c.args[1], w, c.args[2], st.line))
                return
            if isinstance(c, Call) and c.name in ("prefetch_l1", "prefetch_nta"):
                if len(c.args) != 2:
                    raise HLErr(f"{self.src}: line {st.line}: `{c.name}(base, offset)` takes 2 arguments")
                def _const_off(ex):
                    if isinstance(ex, Num):
                        return ex.val
                    if isinstance(ex, BinOp):
                        l, r = _const_off(ex.left), _const_off(ex.right)
                        if l is not None and r is not None:
                            return _const_eval_binop(ex.op, l, r)
                    return None
                off_v = _const_off(c.args[1])
                if off_v is None:
                    raise HLErr(
                        f"{self.src}: line {st.line}: `{c.name}(base, offset)` requires a constant immediate offset "
                        f"(compute dynamic pointer `let p: u64 := base +% idx` explicitly before `{c.name}(p, 0)`)"
                    )
                def _emit_prfm(base_r, disp):
                    if self.arch == "x86_64":
                        if not (-(1 << 31) <= disp < (1 << 31)):
                            raise HLErr(f"{self.src}: line {st.line}: `{c.name}` offset {disp} out of signed 32-bit range")
                        mn = "prefetcht0" if c.name == "prefetch_l1" else "prefetchnta"
                        d_str = f" + {disp}" if disp > 0 else (f" - {-disp}" if disp < 0 else "")
                        self.emit(st.line, f"{mn} [{base_r}{d_str}]")
                    else:
                        if not (0 <= disp <= 32760 and disp % 8 == 0):
                            raise HLErr(
                                f"{self.src}: line {st.line}: AArch64 `{c.name}` (`prfm`) immediate offset {disp} "
                                f"must be in 0..32760 and a multiple of 8"
                            )
                        hint = "pldl1keep" if c.name == "prefetch_l1" else "pldl1strm"
                        self.emit(st.line, f"prfm {hint}, [{base_r}, {disp}]")

                base_e = c.args[0]
                if isinstance(base_e, Var) and base_e.name in self.var_loc and self.var_loc[base_e.name][0] == "buf":
                    _emit_prfm("sp" if self.arch == "arm64" else "rsp", self.var_loc[base_e.name][1] + off_v)
                else:
                    with self._hold_expr(base_e, why=f"address for `{c.name}`") as base_r:
                        _emit_prfm(base_r, off_v)
                return
            if isinstance(c, Call) and c.name in ("stream_u32x4", "stream_u32x16"):
                if len(c.args) != 3 or not isinstance(c.args[0], Var):
                    raise HLErr(f"{self.src}: line {st.line}: `{c.name}(dst, off, vec)` expects (buffer, offset, vector)")
                if self.arch != "x86_64":
                    raise HLErr(
                        f"{self.src}: line {st.line}: `{c.name}` (`vmovntdq`) is x86-64 only; "
                        f"on `arm64` use `stream_u32x4x2(dst, off, v0, v1)` or `stream_u64x2(dst, off, w0, w1)`"
                    )
                w = "u32x4" if c.name == "stream_u32x4" else "u32x16"
                with self._hold_vec_expr(c.args[2], w, st.line) as vr:
                    with self._emit_addr_held(st.line, c.args[0].name, c.args[1], align_req=1) as (base, disp):
                        d_str = f" + {disp}" if disp > 0 else (f" - {-disp}" if disp < 0 else "")
                        self.emit(st.line, f"vmovntdq [{base}{d_str}], {vr}")
                return
            if isinstance(c, Call) and c.name == "stream_u64x2":
                if len(c.args) != 4 or not isinstance(c.args[0], Var):
                    raise HLErr(f"{self.src}: line {st.line}: `stream_u64x2(dst, off, w0, w1)` expects 4 arguments")
                if self.arch != "arm64":
                    raise HLErr(
                        f"{self.src}: line {st.line}: `stream_u64x2` (`stnp`) is AArch64 only; "
                        f"on `x86_64` use `stream_u32x4` or `stream_u32x16`"
                    )
                with self._hold_expr(c.args[2], why="first u64 operand of `stream_u64x2`") as r0:
                    with self._hold_expr(c.args[3], avoid=(r0,), why="second u64 operand of `stream_u64x2`") as r1:
                        with self._emit_addr_held(st.line, c.args[0].name, c.args[1], avoid=(r0, r1), align_req=8) as (base, disp):
                            if not (0 <= disp <= 504 and disp % 8 == 0):
                                raise HLErr(
                                    f"{self.src}: line {st.line}: AArch64 `stream_u64x2` (`stnp`) offset {disp} "
                                    f"must be in 0..504 and a multiple of 8"
                                )
                            self.emit(st.line, f"stnp {r0}, {r1}, [{base}, {disp}]")
                return
            if isinstance(c, Call) and c.name == "stream_u32x4x2":
                if len(c.args) != 4 or not isinstance(c.args[0], Var):
                    raise HLErr(f"{self.src}: line {st.line}: `stream_u32x4x2(dst, off, v0, v1)` expects 4 arguments")
                if self.arch != "arm64":
                    raise HLErr(
                        f"{self.src}: line {st.line}: `stream_u32x4x2` (`stnp q`) is AArch64 only; "
                        f"on `x86_64` use `stream_u32x4` or `stream_u32x16`"
                    )
                with self._hold_vec_expr(c.args[2], "u32x4", st.line) as vr0:
                    with self._hold_vec_expr(c.args[3], "u32x4", st.line, avoid=(vr0,)) as vr1:
                        with self._emit_addr_held(st.line, c.args[0].name, c.args[1], align_req=16) as (base, disp):
                            if not (0 <= disp <= 1008 and disp % 16 == 0):
                                raise HLErr(
                                    f"{self.src}: line {st.line}: AArch64 `stream_u32x4x2` (`stnp q`) offset {disp} "
                                    f"must be in 0..1008 and a multiple of 16"
                                )
                            self.emit(st.line, f"stnp q{vr0[1:]}, q{vr1[1:]}, [{base}, {disp}]")
                return
            self._emit_call(c, dst=None)
            return

        if isinstance(st, IfStmt):
            else_lbl = self.fresh_label("else")
            end_lbl = self.fresh_label("endif")
            then_facts = [f for cc in _extract_conjuncts(st.cond) if (f := _cmp_to_fact(cc, self.ro_dyn_bytes)) is not None]
            else_facts = [f for cc in _extract_conjuncts(_negate_cond(st.cond)) if (f := _cmp_to_fact(cc, self.ro_dyn_bytes)) is not None]
            if not st.else_body:
                self._emit_branch(st.cond, end_lbl, jump_if_true=False)
                saved_facts = list(self.active_facts)
                saved_aliases = dict(self.pure_aliases)
                saved_owner = dict(self.reg_owner)
                saved_slots = dict(self.slot_owner)
                self.active_facts.extend(then_facts)
                self.lower_stmts(st.then_body)
                then_exits = _stmts_always_exit(st.then_body)
                if then_exits:
                    # Dead `then` branch never falls through: restore pre-`if` state and keep negated guard!
                    self.reg_owner = saved_owner
                    self.slot_owner = saved_slots
                    self.active_facts = saved_facts + else_facts
                    self.pure_aliases = saved_aliases
                else:
                    w_then = _written_vars(st.then_body)
                    self.reg_owner = {r: v for r, v in saved_owner.items() if self.reg_owner.get(r) == v}
                    self.slot_owner = {o: v for o, v in saved_slots.items() if self.slot_owner.get(o) == v}
                    self.active_facts = [(fs, fv) for fs, fv in saved_facts if not (fv & w_then)]
                    self.pure_aliases = {k: v for k, v in saved_aliases.items() if k not in w_then and not (v[1] & w_then)}
                self.emit(st.line, f"{end_lbl}:")
            else:
                self._emit_branch(st.cond, else_lbl, jump_if_true=False)
                saved_facts = list(self.active_facts)
                saved_aliases = dict(self.pure_aliases)
                saved_owner = dict(self.reg_owner)
                saved_slots = dict(self.slot_owner)
                self.active_facts.extend(then_facts)
                self.lower_stmts(st.then_body)
                then_owner = dict(self.reg_owner)
                then_slots = dict(self.slot_owner)
                then_aliases = dict(self.pure_aliases)
                then_exits = _stmts_always_exit(st.then_body)
                if not then_exits:
                    self.emit(st.line, f"{'b' if self.arch == 'arm64' else 'jmp'} {end_lbl}")
                self.emit(st.line, f"{else_lbl}:")
                self.reg_owner = dict(saved_owner)
                self.slot_owner = dict(saved_slots)
                self.active_facts = list(saved_facts)
                self.pure_aliases = dict(saved_aliases)
                self.active_facts.extend(else_facts)
                self.lower_stmts(st.else_body)
                else_owner = dict(self.reg_owner)
                else_slots = dict(self.slot_owner)
                else_aliases = dict(self.pure_aliases)
                else_exits = _stmts_always_exit(st.else_body)
                if then_exits and else_exits:
                    self.reg_owner = {}
                    self.slot_owner = {}
                    self.active_facts = []
                    self.pure_aliases = {}
                elif then_exits:
                    w_else = _written_vars(st.else_body)
                    self.reg_owner = else_owner
                    self.slot_owner = else_slots
                    self.active_facts = [(fs, fv) for fs, fv in (saved_facts + else_facts) if not (fv & w_else)]
                    self.pure_aliases = else_aliases
                    self.emit(st.line, f"{end_lbl}:")
                elif else_exits:
                    w_then = _written_vars(st.then_body)
                    self.reg_owner = then_owner
                    self.slot_owner = then_slots
                    self.active_facts = [(fs, fv) for fs, fv in (saved_facts + then_facts) if not (fv & w_then)]
                    self.pure_aliases = then_aliases
                    self.emit(st.line, f"{end_lbl}:")
                else:
                    w_both = _written_vars(st.then_body) | _written_vars(st.else_body)
                    self.reg_owner = {r: v for r, v in then_owner.items() if else_owner.get(r) == v}
                    self.slot_owner = {o: v for o, v in then_slots.items() if else_slots.get(o) == v}
                    self.active_facts = [(fs, fv) for fs, fv in saved_facts if not (fv & w_both)]
                    self.pure_aliases = {k: v for k, v in saved_aliases.items() if k not in w_both and not (v[1] & w_both)}
                    self.emit(st.line, f"{end_lbl}:")
            return

        if isinstance(st, WhileStmt):
            head_lbl = self.fresh_label("while")
            end_lbl = self.fresh_label("endwhile")
            wvars = _written_vars(st.body)
            self.emit(st.line, f"{head_lbl}:")
            loop_parts, loop_pfs = self._emit_loop_place(
                st.line, wvars, st.maintains, st.writes, st.decreases,
                outer_vars=self.defined_vars,
                clobbered_regs=self._loop_body_clobbered_regs(st.body),
            )
            lp_rec = {
                "kind": "while", "line": st.line, "end_line": st.line, "head_lbl": head_lbl, "end_lbl": end_lbl,
                "maintains": list(st.maintains), "decreases": st.decreases,
                "writes": [_fmt_write_clause(w) for w in st.writes],
                "place_facts": loop_pfs,
            }
            self.active_place = ("loops", len(self.loops_meta))
            self.loops_meta.append(lp_rec)
            body_out_start = len(self.out_lines)
            self._emit_branch(st.cond, end_lbl, jump_if_true=False)
            self.loop_stack.append((head_lbl, end_lbl, head_lbl))
            self.loop_writes.append(list(st.writes))
            saved_facts = list(self.active_facts)
            saved_aliases = dict(self.pure_aliases)
            saved_owner = dict(self.reg_owner)
            saved_slots = dict(self.slot_owner)
            # Inside the loop, drop stale pre-loop facts about loop-mutated vars and carry
            # the loop's own `maintains` clauses + entry guard so inner `join`s inherit them.
            self.active_facts = [(fs, fv) for fs, fv in saved_facts if not (fv & wvars)]
            self.pure_aliases = {k: v for k, v in saved_aliases.items() if k not in wvars and not (v[1] & wvars)}
            for lp in loop_parts:
                self.active_facts.append((lp, self._spec_fact_vars(lp)))
            self.active_facts.extend(
                f for cc in _extract_conjuncts(st.cond) if (f := _cmp_to_fact(cc, self.ro_dyn_bytes)) is not None
            )
            self.lower_stmts(st.body)
            lp_rec["end_line"] = max((ln for ln, _ in self.out_lines[body_out_start:]), default=st.line)
            self.reg_owner = {r: v for r, v in saved_owner.items() if self.reg_owner.get(r) == v}
            self.slot_owner = {o: v for o, v in saved_slots.items() if self.slot_owner.get(o) == v}
            self.active_facts = [(fs, fv) for fs, fv in saved_facts if not (fv & wvars)]
            self.pure_aliases = {k: v for k, v in saved_aliases.items() if k not in wvars and not (v[1] & wvars)}
            self.loop_writes.pop()
            self.loop_stack.pop()
            self.emit(st.line, f"{'b' if self.arch == 'arm64' else 'jmp'} {head_lbl}")
            self.emit(st.line, f"{end_lbl}:")
            return

        if isinstance(st, StackDeclStmt):
            return

        if isinstance(st, ForStmt):
            head_lbl = self.fresh_label("for")
            step_lbl = self.fresh_label("for_step")
            end_lbl = self.fresh_label("endfor")
            # Initialize loop counter `var := lo`
            kind, loc = self.var_loc[st.var]
            if kind == "reg":
                self._eval_scalar(st.lo, loc)
                self.reg_owner[loc] = st.var
            else:
                with self._temp_reg(st.line) as tr:
                    self._eval_scalar(st.lo, tr)
                    self._store_var(st.line, st.var, tr)
            wvars = _written_vars(st.body) | {st.var}
            extra = []
            lo_lin = _linear_to_spec(st.lo)
            hi_lin = _linear_to_spec(st.hi)
            if lo_lin is not None and not (lo_lin[1] & wvars):
                extra.append(f"{lo_lin[0]} <= {st.var}")
            if hi_lin is not None and not (hi_lin[1] & wvars):
                if st.step == 1:
                    extra.append(f"{st.var} <= {hi_lin[0]}")
                else:
                    extra.append(f"{st.var} <= {hi_lin[0]} + {st.step - 1}")
            if st.step > 1 and isinstance(st.lo, Num):
                extra.append(f"({st.var} % {st.step}) == {st.lo.val % st.step}")
            dec = st.decreases
            if dec is None and hi_lin is not None and not (hi_lin[1] & wvars):
                dec = f"{hi_lin[0]} - {st.var}" if st.step == 1 else f"{hi_lin[0]} + {st.step - 1} - {st.var}"
            if dec is None:
                raise HLErr(
                    f"{self.src}: line {st.line}: `for {st.var} in ...` upper bound is not a loop-invariant linear expression "
                    f"(e.g. a memory load or modified variable); bind `let hi = ...` before the loop and write "
                    f"`for {st.var} in ... .. hi` (or add an explicit `decreases ...` clause)"
                )
            self.emit(st.line, f"{head_lbl}:")
            loop_parts, loop_pfs = self._emit_loop_place(
                st.line, wvars, st.maintains, st.writes, dec,
                extra_facts=extra, outer_vars=self.defined_vars,
                clobbered_regs=self._loop_body_clobbered_regs(st.body),
            )
            lp_rec = {
                "kind": "for", "line": st.line, "end_line": st.line, "head_lbl": head_lbl, "end_lbl": end_lbl,
                "maintains": list(st.maintains) + list(extra), "decreases": dec,
                "writes": [_fmt_write_clause(w) for w in st.writes],
                "place_facts": loop_pfs,
            }
            self.active_place = ("loops", len(self.loops_meta))
            self.loops_meta.append(lp_rec)
            body_out_start = len(self.out_lines)
            self.defined_vars.add(st.var)
            saved_facts = list(self.active_facts)
            saved_aliases = dict(self.pure_aliases)
            saved_owner = dict(self.reg_owner)
            saved_slots = dict(self.slot_owner)
            if kind == "reg":
                self.reg_owner[loc] = st.var
            elif kind == "spill":
                self.slot_owner[loc] = st.var
            # Loop guard: `i < hi` (or `i + step <= hi`? Standard: `i < hi` — matches `0..hi`)
            self._emit_branch(Cmp("<", Var(st.var, st.line), st.hi, st.line), end_lbl, jump_if_true=False)
            self.loop_stack.append((head_lbl, end_lbl, step_lbl))
            self.loop_writes.append(list(st.writes))
            self.active_facts = [(fs, fv) for fs, fv in saved_facts if not (fv & wvars)]
            self.pure_aliases = {k: v for k, v in saved_aliases.items() if k not in wvars and not (v[1] & wvars)}
            for ef in extra:
                self.active_facts.append((ef, self._spec_fact_vars(ef)))
            for lp in loop_parts:
                self.active_facts.append((lp, self._spec_fact_vars(lp)))
            if hi_lin is not None:
                self.active_facts.append((f"{st.var} + 1 <= {hi_lin[0]}", {st.var} | hi_lin[1]))
            self.lower_stmts(st.body)
            lp_rec["end_line"] = max((ln for ln, _ in self.out_lines[body_out_start:]), default=st.line)
            self.loop_writes.pop()
            self.loop_stack.pop()
            self.emit(st.line, f"{step_lbl}:")
            self._lower_stmt(AssignStmt(st.var, "+=", Num(st.step, st.line), st.line))
            self.reg_owner = {r: v for r, v in saved_owner.items() if self.reg_owner.get(r) == v}
            self.slot_owner = {o: v for o, v in saved_slots.items() if self.slot_owner.get(o) == v}
            self.active_facts = [(fs, fv) for fs, fv in saved_facts if not (fv & wvars)]
            self.pure_aliases = {k: v for k, v in saved_aliases.items() if k not in wvars and not (v[1] & wvars)}
            self.emit(st.line, f"{'b' if self.arch == 'arm64' else 'jmp'} {head_lbl}")
            self.emit(st.line, f"{end_lbl}:")
            if not self._has_direct_break(st.body) and hi_lin is not None and not (hi_lin[1] & wvars):
                self.active_facts.append((f"{hi_lin[0]} <= {st.var}", {st.var} | hi_lin[1]))
            return

        if isinstance(st, BreakStmt):
            if not self.loop_stack:
                raise HLErr(f"{self.src}: line {st.line}: `break` outside loop")
            self.emit(st.line, f"{'b' if self.arch == 'arm64' else 'jmp'} {self.loop_stack[-1][1]}")
            return

        if isinstance(st, ContinueStmt):
            if not self.loop_stack:
                raise HLErr(f"{self.src}: line {st.line}: `continue` outside loop")
            self.emit(st.line, f"{'b' if self.arch == 'arm64' else 'jmp'} {self.loop_stack[-1][2]}")
            return

        if isinstance(st, JoinStmt):
            active_w = st.writes or (self.loop_writes[-1] if self.loop_writes else getattr(st, "_carried_writes", []))
            extra_f = [] if self.loop_writes else list(getattr(st, "_carried_facts", ()))
            join_parts, join_pfs = self._emit_loop_place(st.line, set(), list(st.facts) + extra_f, active_w, None, outer_vars=self.defined_vars)
            self.active_place = ("joins", len(self.joins_meta))
            self.joins_meta.append({
                "line": st.line,
                "maintains": list(st.facts),
                "writes": [_fmt_write_clause(w) for w in active_w],
                "place_facts": join_pfs,
                "_out_idx": len(self.out_lines),
            })
            for jp in join_parts:
                self.active_facts.append((jp, self._spec_fact_vars(jp)))
            return

        if isinstance(st, ReturnStmt):
            if st.expr is not None:
                if tail_call_eligible(st.expr, self):
                    self._emit_call(st.expr, tail=True)
                    return
                ret_reg = "x0" if self.arch == "arm64" else "rax"
                self._eval_scalar(st.expr, ret_reg)
            self._emit_epilogue(st.line)
            self.emit(st.line, "ret")
            return

        raise HLErr(f"{self.src}: unhandled statement {type(st).__name__}")

    def lower(self):
        first_ln = self.stmts[0].line if self.stmts else 1
        self._emit_prologue(first_ln)
        self.lower_stmts(self.stmts)
        # Void functions without trailing `return`
        if not _stmts_always_exit(self.stmts):
            if not self.out_lines or (self.out_lines[-1][1] not in ("ret",) and not self.out_lines[-1][1].startswith(("jmp ", "b "))):
                last_ln = self.stmts[-1].line if self.stmts else first_ln
                self._emit_epilogue(last_ln)
                self.emit(last_ln, "ret")
        lines_out = [txt for _, txt in self.out_lines]
        verify_lowered_invariants(self, lines_out)
        clobbered = _compute_clobbered_regs(lines_out, self.arch, self.callee_saved, self.callee_clobbers, self_name=self.fn_name, self_preserved=self.self_passthrough_regs, has_return=self.has_return)
        auto_calling = _build_auto_calling(self.params, self.arch, clobbered, has_return=self.has_return, arg_regs=self.fn_arg_regs)
        joins_out = []
        for jn in self.joins_meta:
            idx0 = jn.get("_out_idx", 0)
            in_blk = False
            inst_ln = jn["line"]
            for ln, txt in self.out_lines[idx0:]:
                ts = txt.strip()
                if in_blk:
                    if ts == "}":
                        in_blk = False
                    continue
                if ts in ("place {", "check {"):
                    in_blk = True
                    continue
                if not ts or ts.endswith(":"):
                    continue
                inst_ln = ln
                break
            joins_out.append({k: v for k, v in jn.items() if k != "_out_idx"} | {"inst_line": inst_ln})
        return {
            "lines": lines_out,
            "line_nos": [ln for ln, _ in self.out_lines],
            "var_map": self.var_map,
            "spills": self.spills,
            "frame_bytes": self.frame_bytes,
            "total_stack": self.total_stack,
            "callee_saved": list(self.callee_saved),
            "clobbered": clobbered,
            "auto_calling": auto_calling,
            "arg_regs": list(self.fn_arg_regs),
            "arch": self.arch,
            "self_call_line": self.self_call_line,
            "local_stack": self.total_stack,
            "stack_breakdown": dict(getattr(self, "stack_breakdown", {})),
            "loops": list(self.loops_meta),
            "joins": joins_out,
            "place_at": self.place_at,
        }




def _declared_on_stack(stmts, where, arch):
    """The declarations at `where` (each a name and its line) taken as if `stack(ARCH) ` were written before them."""
    for st in stmts:
        if isinstance(st, LetStmt):
            if (st.name, st.line) in where and st.on_stack is not True:
                st.on_stack = frozenset(set(st.on_stack or ()) | {arch})
        elif isinstance(st, IfStmt):
            _declared_on_stack(st.then_body, where, arch)
            _declared_on_stack(st.else_body, where, arch)
        elif isinstance(st, (WhileStmt, ForStmt, BlockStmt)):
            _declared_on_stack(st.body, where, arch)


# How many declarations are tried on the stack for one function before the search for a set stops.
MOST_MOVED = 96


def without_a_register(first, lower):
    """What follows a function's first variable without a register (`first`, as the allocator raised it): the
    function is lowered again and again, each time with one more declaration taken as on the stack, the least
    used of those that make room, until every variable has a register or nothing more can be moved.
    `lower(where)` lowers the function with the declarations at `where` on the stack.
    Gives (`moved`, `res`, `then`): the declarations taken, each (name, line, `let` or `var`), in the order
    taken; what the function is lowered to with them there (None where it is not lowered); and the refusal
    that is left (None where there is none)."""
    moved, stop = [], first
    while len(moved) < MOST_MOVED:
        info = getattr(stop, "no_register", None)
        one = next((c for c in info["movable"] if c not in moved), None) if info else None
        if one is None:
            break
        moved.append(one)
        try:
            return moved, lower(list(moved)), None
        except HLErr as exc:
            stop = exc
    return moved, None, stop


def say_without_a_register(first, moved, then=None, over_stack=None):
    """The whole report of a function with variables without a register: the first of them as the allocator
    said it, the declarations that were moved to the stack to give every one a register, and what is left:
    nothing (the set is given as the thing to do); a stack that has no room for them (`over_stack`: the bytes
    needed and the bytes the contract says); a variable for which nothing can be moved; or another refusal."""
    info = first.no_register
    fn, arch = info["fn"], info["arch"]
    ptypes = info.get("param_types") or {}
    n = len(moved)
    out = list(info["head"])
    listed = [
        (f"    line {line}: `frame({arch}) {name}: ...`" if role == "param"
         else f"    line {line}: `frame({arch}) {role} {name}`")
        for name, line, role in sorted(moved, key=lambda m: (m[1], m[0]))
    ]
    fix = info["fix"]
    if over_stack is not None:
        need, has = over_stack
        at = ", ".join(str(line) for line in sorted(m[1] for m in moved))
        out.append(f"  {n} variable{'s' if n != 1 else ''} of fn `{fn}` {'have' if n != 1 else 'has'} no register, and its stack has no "
                   f"room for that many: with the {n} least used on the stack (line{'s' if n != 1 else ''} {at}) it needs {need} bytes, "
                   f"and its contract says `stack({has})`")
        fix = [f for f in fix if f[0] in ("narrow", "split", "no-room")]
    elif then is None:
        out.append(f"  {n} declaration{'s' if n != 1 else ''} on the stack make{'' if n != 1 else 's'} every variable of fn `{fn}` fit "
                   f"(checked by lowering it so):")
        out += listed
        fix = [("write", f"    - write `frame({arch}) ` before each declaration above")] + _or([f for f in fix if f[0] != "example"])
    elif getattr(then, "no_register", None) is not None and any(c not in moved for c in then.no_register["movable"]):
        out.append(f"  with {n} declarations on the stack there are still variables of fn `{fn}` without a register: "
                   f"it has to hold fewer values at a time")
        fix = [f for f in fix if f[0] in ("narrow", "split")]
    elif getattr(then, "no_register", None) is not None:
        if moved:
            out.append(f"  trial: moving {n} declaration{'s' if n != 1 else ''} to the stack clears the first overflow, but lowering still fails later:")
            out += listed
            out.append("  next blocker with that trial:")
            out += ["    " + line for line in then.no_register["head"]]
        out.append(f"  no further variable of fn `{fn}` can be moved to the stack to clear that blocker")
        fix = then.no_register["fix"]
    else:
        out.append(f"  {n} declaration{'s' if n != 1 else ''} on the stack give{'' if n != 1 else 's'} every variable of fn `{fn}` a register:")
        out += listed
        out.append("  with them there, the compiler stops at:")
        out += ["    " + line for line in str(then).split("\n")]
        fix = [("write", f"    - write `frame({arch}) ` before each declaration above, and see to what the compiler then stops at")] \
            + _or([f for f in fix if f[0] != "example"])
    return "\n".join(out + ["  how to fix:"] + [text for _, text in fix])


def _or(fix):
    """The advice that follows another piece of advice: each `- ` that is not yet one begins with `or`."""
    return [(kind, text if text.startswith(("    - or ", "    - note:", "    - do NOT")) else "    - or " + text[len("    - "):])
            for kind, text in fix]


def lower_hl_stmts(fn_name, params, stmts, arch, src="<ode>", fn_names=None, explicit_stack=False, callee_clobbers=None, needs=(), writable_bufs=(), allow_private_args=False, callee_arg_regs=None, callee_param_names=None, callee_ret_specs=None, stack_budget=None, on_stack=(), fn_line=1, file_consts=None, spec_def_names=None, extra_preserves=(), preserves_all=False, has_return=True, source_lines=(), first_line=1, param_storage=None):
    """Deterministically lower pre-typed Ode 2.0 `hl_ast` statements to `odec` assembly + metadata."""
    import copy as _copy
    stmts = _copy.deepcopy(stmts)
    pstorage = dict(param_storage) if param_storage else {}
    if on_stack:
        local_on_stack = set()
        for item in on_stack:
            if len(item) == 3 and item[2] == "param":
                pname = item[0]
                cur = pstorage.get(pname, False)
                if cur is not True:
                    pstorage[pname] = frozenset(set(cur or ()) | {arch})
            else:
                local_on_stack.add((item[0], item[1]))
        if local_on_stack:
            _declared_on_stack(stmts, local_on_stack, arch)

    def _run_once(ep, allow_r11=True):
        lw = HLLower(fn_name, params, arch, stmts, src, fn_names=fn_names, explicit_stack=explicit_stack, callee_clobbers=callee_clobbers, needs=needs, writable_bufs=writable_bufs, allow_private_args=allow_private_args, callee_arg_regs=callee_arg_regs, callee_param_names=callee_param_names, callee_ret_specs=callee_ret_specs, stack_budget=stack_budget, param_storage=pstorage, allow_x86_r11=allow_r11, fn_line=fn_line, file_consts=file_consts, spec_def_names=spec_def_names, extra_preserves=ep, has_return=has_return)
        try:
            return lw, lw.lower()
        except HLErr as exc:
            if arch == "x86_64" and allow_r11 and lw._alloc_scratch_regs and (
                "needs a temporary register" in str(exc) or "scratch pool" in str(exc)
            ):
                lw2 = HLLower(fn_name, params, arch, stmts, src, fn_names=fn_names, explicit_stack=explicit_stack, callee_clobbers=callee_clobbers, needs=needs, writable_bufs=writable_bufs, allow_private_args=allow_private_args, callee_arg_regs=callee_arg_regs, callee_param_names=callee_param_names, callee_ret_specs=callee_ret_specs, stack_budget=stack_budget, param_storage=pstorage, allow_x86_r11=False, fn_line=fn_line, file_consts=file_consts, spec_def_names=spec_def_names, extra_preserves=ep, has_return=has_return)
                return lw2, lw2.lower()
            raise

    lowerer, res = _run_once(tuple(extra_preserves or ()))
    if preserves_all:
        ret_reg = "x0" if arch == "arm64" else "rax"
        cur_ep = list(extra_preserves or ())
        for _ in range(3):
            need_save = [
                r for r in sorted(res["clobbered"])
                if r not in lowerer.callee_saved
                and r not in ("rsp", "sp", "x30")
                and (not has_return or r != ret_reg)
            ]
            if not need_save:
                break
            cur_ep = list(dict.fromkeys(cur_ep + need_save))
            lowerer, res = _run_once(tuple(cur_ep))
    src_by_no = {first_line + i: raw.rstrip() for i, raw in enumerate(source_lines)}
    groups = []
    for ln, asm_txt in zip(res["line_nos"], res["lines"]):
        if groups and groups[-1][0] == ln:
            groups[-1][2].append(asm_txt)
        else:
            groups.append((ln, src_by_no.get(ln, ""), [asm_txt]))
    res["line_groups"] = groups
    return res


def format_asm_report(fn_name, hl_meta, line_map=None):
    """Format the `< 50 ms` `ode advise --asm` register/spill map and side-by-side lowering view."""
    out = []
    arch = hl_meta["arch"]
    spills = hl_meta["spills"]
    saved = ", ".join(hl_meta["callee_saved"]) if hl_meta["callee_saved"] else "none"
    out.append(f"High-Level Ode lowering ({fn_name}, {arch}): stack {hl_meta['total_stack']} B, "
               f"callee-saved: {saved}, spills: {spills}")
    if hl_meta["var_map"]:
        out.append("  variables:")
        for nm, role, loc, note in hl_meta["var_map"]:
            tail = f"  ({note})" if note else ""
            out.append(f"    {nm:<14s} {role:<18s} -> {loc}{tail}")
    out.append("  lowering (source -> exact instructions):")
    for ln, src_txt, asm_list in hl_meta["line_groups"]:
        s = src_txt.strip()
        if s:
            out.append(f"    {ln:4d} | {s}")
        for a in asm_list:
            out.append(f"         |   {a}")
    return "\n".join(out)
