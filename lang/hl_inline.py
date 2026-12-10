#!/usr/bin/env python3
"""High-Level Ode Phase 2: Checked `inline fn` Parsing and AST Expansion."""
import re
from dataclasses import dataclass
from hl_ast import (
    HLErr, HLParser, RawReg, Num, Var, IndexLoad, BinOp, Cmp, BoolOp, NotOp, Select, Call,
    LetStmt, BufStmt, AssignStmt, StoreStmt, IfStmt, WhileStmt, ForStmt, StackDeclStmt,
    ReturnStmt, BreakStmt, ContinueStmt, JoinStmt, CheckStmt, ExprStmt, BlockStmt,
    _calls_a_fn, _const_eval_expr, _const_eval_binop, _const_eval_cond, _has_real_call_expr,
    _is_on_stack, _mutated_vars, _negate_cond, _used_vars_expr, expand_unrolls, expr_children, is_hl_body,
)

# ---------------------------------------------------------------------------
# Wirth-style High-Level `inline fn` with `var`, `const`, `-> ty`, & contracts
# ---------------------------------------------------------------------------

@dataclass
class HLInline:
    name: str
    params: list          # [(param_name, param_ty, mode)] where mode in ("val", "var", "const")
    stmts: list
    line: int
    ret_ty: str = None    # "u64", "u8", "u32", "u32x4", "u32x16", or None
    requires: tuple = ()  # tuple[str, ...] from contract `requires` clauses
    returns: str = None   # raw spec expr from `returns <expr>` (or None)
    ensures: tuple = ()   # tuple[str, ...] from extra postconditions (if any)


def is_hl_inline(raw_text):
    """Return True if an `inline fn ... { ... }` declaration is a High-Level Ode inline
    (typed HL params / `var` / `const` params, `-> ty`, or HL body; no raw-asm `distinct`/`changes`)."""
    bopen = raw_text.find("{")
    if bopen == -1:
        return False
    hdr = raw_text[:bopen]
    if re.search(r"\b(?:distinct|changes)\b", hdr):
        return False
    p1 = hdr.find("(")
    p2 = hdr.rfind(")")
    if p1 != -1 and p2 > p1:
        params_s = hdr[p1 + 1:p2]
        if re.search(r"\b(?:var|const)\s+[A-Za-z_]\w*\s*:", params_s):
            return True
        if re.search(r":\s*(?:(?:[A-Za-z0-9_]+\s+)?(?:bytes|u32)|ptr|u64|u32|u8|u32x4|u32x16|number)\b", params_s):
            return True
        if "->" in hdr[p2 + 1:]:
            return True
    body_lines = raw_text[bopen + 1:raw_text.rfind("}")].splitlines()
    return is_hl_body(body_lines)


def parse_hl_inline_params(name, pstr, first_line, src="<ode>"):
    """Parse `[var|const] name: type, ...` -> `[(pname, pty, mode)]`."""
    params = []
    seen = set()
    if pstr.strip():
        for raw_p in pstr.split(","):
            ps = raw_p.strip()
            if not ps:
                continue
            pm = re.fullmatch(
                r"(?:(var|const)\s+)?([A-Za-z_]\w*)\s*:\s*(?:([A-Za-z0-9_]+)\s+(?:bytes|u32)|([A-Za-z0-9_]+))",
                ps,
            )
            if not pm:
                eg = f"{ps}: u64" if re.fullmatch(r"[A-Za-z_]\w*", ps) else "x: u64` or `const k: u64"
                raise HLErr(
                    f"{src}: line {first_line}: inline fn `{name}`: invalid parameter `{ps}` "
                    f"(every parameter needs a `: type`, e.g. `{eg}`)"
                )
            mode = pm.group(1) or "val"
            pname = pm.group(2)
            pty = "bytes" if pm.group(3) is not None else pm.group(4)
            if pty == "number":
                pty = "u64"
            if mode == "const" and pty not in ("u64", "u32", "u8"):
                raise HLErr(
                    f"{src}: line {first_line}: inline fn `{name}`: `const {pname}` must have an integer type (`u64`/`u8`), not `{pty}`"
                )
            if pname in seen:
                raise HLErr(f"{src}: line {first_line}: inline fn `{name}`: duplicate parameter `{pname}`")
            seen.add(pname)
            params.append((pname, pty, mode))
    return params


def _split_top_level_commas(text):
    parts, cur, depth = [], [], 0
    for ch in text:
        if ch in "([":
            depth += 1
        elif ch in ")]" and depth > 0:
            depth -= 1
        if ch == "," and depth == 0:
            p = "".join(cur).strip()
            if p:
                parts.append(p)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def extract_inline_contract_clauses(clauses_text, name="", first_line=0, src="<ode>"):
    """Extract `(requires_list, returns_expr_or_None, ensures_list)` from a unified `inline fn` contract header."""
    reqs = []
    ret_expr = None
    ens = []
    if not clauses_text or not clauses_text.strip():
        return (), None, ()
    for raw in clauses_text.splitlines():
        s = raw.split("//", 1)[0].strip()
        if not s:
            continue
        m_req = re.match(r"^requires\s+(.+)$", s)
        if m_req:
            for item in _split_top_level_commas(m_req.group(1).strip()):
                if re.match(r"^disjoint\s*\(", item):
                    who = f"inline fn `{name}`" if name else "`inline fn`"
                    raise HLErr(
                        f"{src}: line {first_line}: {who}: `requires {item}` is not allowed on an `inline fn` "
                        f"(`disjoint(...)` belongs on a checked `fn` contract; inline functions expand into the caller "
                        f"and inherit its disjointness clauses)"
                    )
                reqs.append(item)
            continue
        m_ret = re.match(r"^returns\s+(.+)$", s)
        if m_ret:
            ret_expr = m_ret.group(1).strip()
            continue
        m_ens = re.match(r"^ensures\s+(.+)$", s)
        if m_ens:
            ens.extend(_split_top_level_commas(m_ens.group(1).strip()))
            continue
    return tuple(reqs), ret_expr, tuple(ens)


def build_hl_inline(name, raw_params_text, ret_ty, clauses_text, body_lines, body_start_line, first_line, src="<ode>"):
    """Build a structured `HLInline` from parsed unified `inline fn` components."""
    params = parse_hl_inline_params(name, raw_params_text, first_line, src=src)
    ret_bound = None
    if ret_ty == "u32":
        ret_bound = 4294967296
        ret_ty = "u64"
    elif ret_ty == "u8":
        ret_bound = 256
    elif ret_ty == "number":
        ret_ty = "u64"
    elif ret_ty == "void":
        ret_ty = None
    reqs, ret_expr, ens = extract_inline_contract_clauses(clauses_text, name=name, first_line=first_line, src=src)
    if ret_expr is not None:
        m_bel = re.match(r"^(.*)\s+below\s+(0x[0-9a-fA-F]+|\d+)\s*$", ret_expr)
        if m_bel:
            ret_expr = m_bel.group(1).strip()
            n_val = int(m_bel.group(2), 0)
            if n_val <= 0:
                raise HLErr(f"{src}: line {first_line}: inline fn `{name}`: `below` bound must be positive")
            ret_bound = n_val if ret_bound is None else min(ret_bound, n_val)
    if ret_bound is not None and ret_expr is not None:
        ens = tuple(ens) + (f"result <= {ret_bound - 1}",)
    parser = HLParser(body_lines, body_start_line, src)
    stmts = parser.parse_block_stmts(until_brace=False)
    return HLInline(name, params, stmts, first_line, ret_ty=ret_ty, requires=reqs, returns=ret_expr, ensures=ens)


def parse_hl_inline(raw_text, first_line, src="<ode>"):
    """Parse a High-Level Ode `inline fn NAME([var|const] p: ty, ...) [-> ty] [clauses] { <HL stmts> }`."""
    bopen = raw_text.find("{")
    bclose = raw_text.rfind("}")
    if bopen == -1 or bclose <= bopen:
        raise HLErr(f"{src}: line {first_line}: malformed `inline fn` block")
    hdr = raw_text[:bopen]
    m = re.match(
        r"^\s*inline\s+fn\s+([A-Za-z_]\w*)\s*(?:for\s+\w+\s*)?\((.*?)\)\s*(?:->\s*([A-Za-z0-9_]+)\s*)?(.*)$",
        hdr,
        re.S,
    )
    if not m:
        raise HLErr(f"{src}: line {first_line}: invalid High-Level `inline fn` header `{hdr.strip()}`")
    name, pstr, ret_ty, clauses_text = m.group(1), m.group(2), m.group(3), m.group(4)
    if ret_ty is not None and ret_ty not in ("u64", "u32", "u8", "u32x4", "u32x16", "number", "void"):
        raise HLErr(f"{src}: line {first_line}: inline fn `{name}`: unsupported return type `{ret_ty}`")
    body_start_line = first_line + raw_text[:bopen].count("\n")
    body_lines = raw_text[bopen + 1:bclose].split("\n")
    return build_hl_inline(name, pstr, ret_ty, clauses_text, body_lines, body_start_line, first_line, src=src)


def _subst_inline_expr(e, vmap, emap, call_line):
    if isinstance(e, Var):
        if e.name in vmap:
            return Var(vmap[e.name], call_line)
        if e.name in emap:
            return emap[e.name]
        return Var(e.name, call_line)
    if isinstance(e, Num):
        return Num(e.val, call_line)
    if isinstance(e, RawReg):
        return RawReg(e.reg, call_line)
    if isinstance(e, IndexLoad):
        if e.buf in vmap:
            buf = vmap[e.buf]
        elif e.buf in emap and isinstance(emap[e.buf], Var):
            buf = emap[e.buf].name
        else:
            buf = e.buf
        return IndexLoad(buf, _subst_inline_expr(e.idx, vmap, emap, call_line), e.width, call_line)
    if isinstance(e, BinOp):
        l = _subst_inline_expr(e.left, vmap, emap, call_line)
        r = _subst_inline_expr(e.right, vmap, emap, call_line)
        if isinstance(l, Num) and isinstance(r, Num):
            val = _const_eval_binop(e.op, l.val, r.val)
            if val is not None:
                return Num(val, call_line)
        return BinOp(e.op, l, r, call_line)
    if isinstance(e, Cmp):
        return Cmp(e.op, _subst_inline_expr(e.left, vmap, emap, call_line), _subst_inline_expr(e.right, vmap, emap, call_line), call_line)
    if isinstance(e, BoolOp):
        return BoolOp(e.op, _subst_inline_expr(e.left, vmap, emap, call_line), _subst_inline_expr(e.right, vmap, emap, call_line), call_line)
    if isinstance(e, NotOp):
        return NotOp(_subst_inline_expr(e.expr, vmap, emap, call_line), call_line)
    if isinstance(e, Select):
        sc = _subst_inline_expr(e.cond, vmap, emap, call_line)
        cv = _const_eval_cond(sc)
        if cv is True:
            return _subst_inline_expr(e.then_e, vmap, emap, call_line)
        if cv is False:
            return _subst_inline_expr(e.else_e, vmap, emap, call_line)
        return Select(
            sc,
            _subst_inline_expr(e.then_e, vmap, emap, call_line),
            _subst_inline_expr(e.else_e, vmap, emap, call_line),
            call_line,
        )
    if isinstance(e, Call):
        return Call(e.name, [_subst_inline_expr(a, vmap, emap, call_line) for a in e.args], call_line)
    return e


def _expr_to_spec_str(e):
    """Best-effort rendering of an HL argument expression for substitution inside `maintains`/`writes`/`decreases`/`requires`/`returns`."""
    if isinstance(e, Var):
        return e.name
    if isinstance(e, Num):
        return str(e.val)
    if isinstance(e, IndexLoad) and e.width == "u8":
        ix = _expr_to_spec_str(e.idx)
        return f"{e.buf}[{ix}]" if ix is not None else None
    if isinstance(e, BinOp) and e.op in ("+", "-", "*", "+%", "-%"):
        a = _expr_to_spec_str(e.left)
        b = _expr_to_spec_str(e.right)
        if a is not None and b is not None:
            op = e.op.rstrip("%")
            return f"({a} {op} {b})"
    return None


def _subst_inline_clause(text, vmap, emap):
    """Substitute `inline fn` parameter names inside `maintains` / `writes` / `decreases` / `requires` / `returns` strings."""
    if not text:
        return text
    repl = {}
    for k, v in vmap.items():
        repl[k] = v
    for k, expr in emap.items():
        if k not in repl:
            rendered = _expr_to_spec_str(expr)
            if rendered is not None:
                repl[k] = rendered
    if not repl:
        return text
    def _sub_tok(m):
        nm = m.group(0)
        return repl.get(nm, nm)
    return re.sub(r"(?<!\.)\b[A-Za-z_][A-Za-z0-9_]*\b(?!\s*\()", _sub_tok, text)


def _subst_inline_stmts(stmts, vmap, emap, prefix, call_line, spec_emap=None):
    out = []
    cur_vmap = dict(vmap)
    cur_spec_em = dict(emap)
    if spec_emap:
        cur_spec_em.update(spec_emap)

    def _sub_clause(txt, vm=None, sem=None):
        vm_use = cur_vmap if vm is None else vm
        sem_use = cur_spec_em if sem is None else sem
        spec_vm = {k: v for k, v in vm_use.items() if k not in sem_use}
        return _subst_inline_clause(txt, spec_vm, sem_use)

    for st in stmts:
        if isinstance(st, LetStmt):
            ne = _subst_inline_expr(st.expr, cur_vmap, emap, call_line) if st.expr is not None else None
            new_nm = f"{prefix}{st.name}"
            cur_vmap[st.name] = new_nm
            cur_spec_em.pop(st.name, None)
            out.append(LetStmt(new_nm, st.ty, ne, st.mutable, call_line, on_stack=st.on_stack))
        elif isinstance(st, AssignStmt):
            tgt = cur_vmap.get(st.target, st.target)
            out.append(AssignStmt(tgt, st.op, _subst_inline_expr(st.expr, cur_vmap, emap, call_line), call_line))
        elif isinstance(st, StoreStmt):
            buf = cur_vmap.get(st.buf, st.buf)
            if st.buf in emap and isinstance(emap[st.buf], Var):
                buf = emap[st.buf].name
            out.append(StoreStmt(buf, _subst_inline_expr(st.idx, cur_vmap, emap, call_line), st.width, _subst_inline_expr(st.expr, cur_vmap, emap, call_line), call_line))
        elif isinstance(st, IfStmt):
            sc = _subst_inline_expr(st.cond, cur_vmap, emap, call_line)
            cv = _const_eval_cond(sc)
            if cv is True:
                out.extend(_subst_inline_stmts(st.then_body, cur_vmap, emap, prefix, call_line, spec_emap=cur_spec_em))
            elif cv is False:
                out.extend(_subst_inline_stmts(st.else_body, cur_vmap, emap, prefix, call_line, spec_emap=cur_spec_em))
            else:
                out.append(IfStmt(
                    sc,
                    _subst_inline_stmts(st.then_body, cur_vmap, emap, prefix, call_line, spec_emap=cur_spec_em),
                    _subst_inline_stmts(st.else_body, cur_vmap, emap, prefix, call_line, spec_emap=cur_spec_em),
                    call_line,
                ))
        elif isinstance(st, WhileStmt):
            out.append(WhileStmt(
                _subst_inline_expr(st.cond, cur_vmap, emap, call_line),
                [_sub_clause(m) for m in st.maintains],
                [(cur_vmap.get(b, emap[b].name if b in emap and isinstance(emap[b], Var) else b),
                  md, _sub_clause(ix), _sub_clause(rh))
                 for b, md, ix, rh in st.writes],
                _sub_clause(st.decreases) if st.decreases else None,
                _subst_inline_stmts(st.body, cur_vmap, emap, prefix, call_line, spec_emap=cur_spec_em),
                call_line,
            ))
        elif isinstance(st, ForStmt):
            nv = f"{prefix}{st.var}"
            inner_vm = dict(cur_vmap)
            inner_vm[st.var] = nv
            inner_sem = dict(cur_spec_em)
            inner_sem.pop(st.var, None)
            out.append(ForStmt(
                nv,
                _subst_inline_expr(st.lo, cur_vmap, emap, call_line),
                _subst_inline_expr(st.hi, cur_vmap, emap, call_line),
                st.step, st.unroll,
                [_sub_clause(m, inner_vm, inner_sem) for m in st.maintains],
                [(inner_vm.get(b, emap[b].name if b in emap and isinstance(emap[b], Var) else b),
                  md, _sub_clause(ix, inner_vm, inner_sem), _sub_clause(rh, inner_vm, inner_sem))
                 for b, md, ix, rh in st.writes],
                _sub_clause(st.decreases, inner_vm, inner_sem) if st.decreases else None,
                _subst_inline_stmts(st.body, inner_vm, emap, prefix, call_line, spec_emap=inner_sem),
                call_line,
                on_stack=st.on_stack,
            ))
        elif isinstance(st, JoinStmt):
            out.append(JoinStmt(
                [_sub_clause(f) for f in st.facts],
                call_line,
            ))
        elif isinstance(st, CheckStmt):
            out.append(CheckStmt(
                [_sub_clause(f) for f in st.facts],
                call_line,
            ))
        elif isinstance(st, ExprStmt):
            out.append(ExprStmt(_subst_inline_expr(st.expr, cur_vmap, emap, call_line), call_line))
        elif isinstance(st, ReturnStmt):
            out.append(ReturnStmt(_subst_inline_expr(st.expr, cur_vmap, emap, call_line) if st.expr is not None else None, call_line))
        elif isinstance(st, BufStmt):
            new_nm = f"{prefix}{st.name}"
            cur_vmap[st.name] = new_nm
            cur_spec_em.pop(st.name, None)
            out.append(BufStmt(new_nm, st.size, st.align, call_line))
        elif isinstance(st, StackDeclStmt):
            mapped_names = []
            for nm in st.names:
                if nm in cur_vmap:
                    mapped_names.append(cur_vmap[nm])
                elif nm in emap and isinstance(emap[nm], Var):
                    mapped_names.append(emap[nm].name)
                else:
                    mapped_names.append(nm)
            out.append(StackDeclStmt(mapped_names, st.on_stack, call_line))
        elif isinstance(st, BlockStmt):
            out.append(BlockStmt(_subst_inline_stmts(st.body, cur_vmap, emap, prefix, call_line, spec_emap=cur_spec_em), call_line))
        elif isinstance(st, (BreakStmt, ContinueStmt)):
            out.append(st)
        else:
            raise HLErr(f"internal: unhandled statement {type(st).__name__} in _subst_inline_stmts")
    return out


def _count_splits_expr(e):
    own = 1 if isinstance(e, (Select, BoolOp)) else 0
    return own + sum(_count_splits_expr(ch) for ch in expr_children(e))


def _count_splits_stmts(stmts):
    total = 0
    for st in stmts:
        if isinstance(st, IfStmt):
            total += 1 + _count_splits_expr(st.cond) + _count_splits_stmts(st.then_body) + _count_splits_stmts(st.else_body)
        elif isinstance(st, LetStmt) and st.expr is not None:
            total += _count_splits_expr(st.expr)
        elif isinstance(st, AssignStmt):
            total += _count_splits_expr(st.expr)
        elif isinstance(st, StoreStmt):
            total += _count_splits_expr(st.idx) + _count_splits_expr(st.expr)
        elif isinstance(st, ReturnStmt) and st.expr is not None:
            total += _count_splits_expr(st.expr)
        elif isinstance(st, ExprStmt):
            total += _count_splits_expr(st.expr)
        elif isinstance(st, (WhileStmt, ForStmt, BlockStmt)):
            total += _count_splits_stmts(st.body)
    return total


def _stmts_has_return(stmts):
    for st in stmts:
        if isinstance(st, ReturnStmt):
            return True
        if isinstance(st, IfStmt) and (_stmts_has_return(st.then_body) or _stmts_has_return(st.else_body)):
            return True
        if isinstance(st, (WhileStmt, ForStmt, BlockStmt)) and _stmts_has_return(st.body):
            return True
    return False


def _stmts_always_return(stmts):
    for st in stmts:
        if isinstance(st, ReturnStmt):
            return True
        if isinstance(st, IfStmt) and st.else_body and _stmts_always_return(st.then_body) and _stmts_always_return(st.else_body):
            return True
        if isinstance(st, BlockStmt) and _stmts_always_return(st.body):
            return True
    return False


def _rewrite_inline_returns(stmts, dst_var, inl_name, call_line, src):
    """Rewrite every `ReturnStmt(e)` inside an expanded `inline fn` body into `AssignStmt(dst_var, ':=', e)`
    via structured tail-continuation (`if c { return e1 } rest` -> `if c { dst := e1 } else { rest }`)."""
    out = []
    i = 0
    n = len(stmts)
    while i < n:
        st = stmts[i]
        if isinstance(st, ReturnStmt):
            if st.expr is None:
                raise HLErr(f"{src}: line {call_line}: value-returning inline fn `{inl_name}` has bare `return` with no expression")
            out.append(AssignStmt(dst_var, ":=", st.expr, call_line))
            break
        if isinstance(st, (WhileStmt, ForStmt)) and _stmts_has_return(st.body):
            raise HLErr(
                f"{src}: line {call_line}: inline fn `{inl_name}` uses `return` inside a loop; "
                f"assign to a `var`, `break`, and `return` after the loop"
            )
        if isinstance(st, BlockStmt):
            if _stmts_always_return(st.body):
                out.extend(_rewrite_inline_returns(st.body, dst_var, inl_name, call_line, src))
                break
            if _stmts_has_return(st.body):
                rest = stmts[i + 1:]
                out.extend(_rewrite_inline_returns(st.body + rest, dst_var, inl_name, call_line, src))
                break
            out.append(BlockStmt(st.body, st.line))
            i += 1
            continue
        if isinstance(st, IfStmt):
            th_ret = _stmts_has_return(st.then_body)
            el_ret = _stmts_has_return(st.else_body)
            if not th_ret and not el_ret:
                out.append(st)
                i += 1
                continue
            rest = stmts[i + 1:]
            th_always = _stmts_always_return(st.then_body)
            el_always = bool(st.else_body) and _stmts_always_return(st.else_body)
            if th_always and el_always:
                out.append(IfStmt(
                    st.cond,
                    _rewrite_inline_returns(st.then_body, dst_var, inl_name, call_line, src),
                    _rewrite_inline_returns(st.else_body, dst_var, inl_name, call_line, src),
                    st.line,
                ))
                break
            if th_always and not st.else_body:
                out.append(IfStmt(
                    st.cond,
                    _rewrite_inline_returns(st.then_body, dst_var, inl_name, call_line, src),
                    _rewrite_inline_returns(rest, dst_var, inl_name, call_line, src),
                    st.line,
                ))
                break
            if th_always and not el_ret:
                out.append(IfStmt(
                    st.cond,
                    _rewrite_inline_returns(st.then_body, dst_var, inl_name, call_line, src),
                    _rewrite_inline_returns(st.else_body + rest, dst_var, inl_name, call_line, src),
                    st.line,
                ))
                break
            if el_always and not th_ret:
                out.append(IfStmt(
                    st.cond,
                    _rewrite_inline_returns(st.then_body + rest, dst_var, inl_name, call_line, src),
                    _rewrite_inline_returns(st.else_body, dst_var, inl_name, call_line, src),
                    st.line,
                ))
                break
            raise HLErr(
                f"{src}: line {call_line}: inline fn `{inl_name}` has a partial early `return` inside `if`; "
                f"return on all paths of the branch or assign to a `var` and `return` at the end"
            )
        out.append(st)
        i += 1
    return out


def _count_var_uses_expr(e, target):
    """Count occurrences of variable `target` in HL expression `e`."""
    own = 1 if (isinstance(e, Var) and e.name == target) or (isinstance(e, IndexLoad) and e.buf == target) else 0
    return own + sum(_count_var_uses_expr(ch, target) for ch in expr_children(e))


def _count_var_uses_stmts(stmts, target):
    """Count dynamic-weighted occurrences of `target` in `stmts` (loop-body uses count x2)."""
    total = 0
    for st in stmts:
        if isinstance(st, LetStmt) and st.expr is not None:
            total += _count_var_uses_expr(st.expr, target)
        elif isinstance(st, AssignStmt):
            total += _count_var_uses_expr(st.expr, target)
        elif isinstance(st, StoreStmt):
            total += (1 if st.buf == target else 0) + _count_var_uses_expr(st.idx, target) + _count_var_uses_expr(st.expr, target)
        elif isinstance(st, ReturnStmt) and st.expr is not None:
            total += _count_var_uses_expr(st.expr, target)
        elif isinstance(st, ExprStmt):
            total += _count_var_uses_expr(st.expr, target)
        elif isinstance(st, IfStmt):
            total += _count_var_uses_expr(st.cond, target)
            total += _count_var_uses_stmts(st.then_body, target) + _count_var_uses_stmts(st.else_body, target)
        elif isinstance(st, BlockStmt):
            total += _count_var_uses_stmts(st.body, target)
        elif isinstance(st, WhileStmt):
            total += 2 * (_count_var_uses_expr(st.cond, target) + _count_var_uses_stmts(st.body, target))
        elif isinstance(st, ForStmt):
            total += _count_var_uses_expr(st.lo, target) + _count_var_uses_expr(st.hi, target)
            total += 2 * _count_var_uses_stmts(st.body, target)
    return total


def _cond_is_nonlinear(c):
    """Return True if `c` contains a branch constraint that `Place.facts` cannot state linearly
    (`||`, `NotOp`, or `!= K` with non-zero `K` / non-simple LHS), so an auto-inserted `JoinStmt`
    inside this branch would silently erase the enclosing branch guard."""
    if isinstance(c, BoolOp):
        if c.op == "||":
            return True
        return _cond_is_nonlinear(c.left) or _cond_is_nonlinear(c.right)
    if isinstance(c, NotOp):
        return True
    if isinstance(c, Cmp) and c.op == "!=":
        if isinstance(c.right, Num) and c.right.val == 0 and isinstance(c.left, (Var, IndexLoad)):
            return False
        if isinstance(c.left, Num) and c.left.val == 0 and isinstance(c.right, (Var, IndexLoad)):
            return False
        return True
    return False


def _expr_has_wrap(e):
    if isinstance(e, BinOp) and e.op in ("+%", "-%"):
        return True
    return any(_expr_has_wrap(c) for c in expr_children(e))


def _stmts_has_wrap(stmts):
    for st in stmts:
        if isinstance(st, (LetStmt, AssignStmt, ExprStmt, ReturnStmt)):
            if st.expr is not None and _expr_has_wrap(st.expr):
                return True
        elif isinstance(st, StoreStmt):
            if _expr_has_wrap(st.idx) or _expr_has_wrap(st.expr):
                return True
        elif isinstance(st, IfStmt):
            if _expr_has_wrap(st.cond) or _stmts_has_wrap(st.then_body) or _stmts_has_wrap(st.else_body):
                return True
        elif isinstance(st, (WhileStmt, ForStmt, BlockStmt)):
            if _stmts_has_wrap(st.body):
                return True
    return False


def _expand_hl_inlines(stmts, hl_inlines, src, depth=0, seq=None, const_env=None, multi_split_seen=None, arch=None, stack_vars=None, under_nonlinear=False):
    """Hygienically expand High-Level `inline fn` calls (statements, `let`/`var`, assignments,
    `return`, and nested expressions) in exact statement order, evaluating `const` params,
    emitting strict `CheckStmt` for `requires`, and auto-`JoinStmt` for contracted branching scalars."""
    if not hl_inlines:
        return stmts
    if seq is None:
        seq = [0]
    if const_env is None:
        const_env = {}
    top_expand = (multi_split_seen is None)
    if multi_split_seen is None:
        multi_split_seen = {"__errs__": [], "__budget__": [0]}
    elif "__budget__" not in multi_split_seen:
        multi_split_seen["__budget__"] = [0]
    if stack_vars is None:
        stack_vars = set()
    if depth > 16:
        raise HLErr(f"{src}: `inline fn` expansion exceeded max depth 16 (recursive inline fn?)")

    def _expand_call(call_e, dst_info, call_line, cenv, stk_vars):
        """Expand `call_e` (where `call_e.name in hl_inlines`).
        `dst_info`:
          - None: void statement call (`ExprStmt`)
          - ("let", name, ty, mutable, on_stack): bind result directly into a new local
          - ("assign", target): assign result directly into an existing variable
          - ("return",): return result directly from enclosing function
        """
        inl = hl_inlines[call_e.name]
        args = call_e.args
        if len(args) != len(inl.params):
            p_desc = ", ".join(
                (f"{mode} {pname}" if mode in ("var", "const") else pname) for pname, _pty, mode in inl.params
            )
            raise HLErr(
                f"{src}: line {call_line}: inline fn `{inl.name}` takes {len(inl.params)} argument(s) "
                f"({p_desc}), got {len(args)}"
            )
        if dst_info is None and inl.ret_ty is not None:
            raise HLErr(
                f"{src}: line {call_line}: inline fn `{inl.name}` returns `{inl.ret_ty}`; bind or assign its result"
            )
        if dst_info is not None and inl.ret_ty is None:
            raise HLErr(
                f"{src}: line {call_line}: inline fn `{inl.name}` has no return type (`-> ty`) and cannot be used as a value"
            )
        seq[0] += 1
        pfx = f"__inl_{seq[0]}_"
        pre_stmts = []
        # First lift any nested value-returning `inline fn` calls inside argument expressions
        lifted_args = []
        for (pname, pty, mode), a in zip(inl.params, args):
            if mode == "const":
                lifted_args.append(a)
            else:
                a_pre, a_new = _lift_expr(a, call_line, cenv, stk_vars)
                pre_stmts.extend(a_pre)
                lifted_args.append(a_new)

        # Collect mutated targets (`var` params + in-place `assign` destination) so call-by-value args never alias
        mutated_targets = set()
        if dst_info is not None and dst_info[0] == "assign":
            mutated_targets.add(dst_info[1])
        for (pname, pty, mode), a in zip(inl.params, lifted_args):
            if mode == "var":
                if not isinstance(a, Var):
                    raise HLErr(
                        f"{src}: line {call_line}: inline fn `{inl.name}` parameter `var {pname}: {pty}` "
                        f"requires a variable argument (bind the expression to a mutable local if you "
                        f"intend to change the local rather than the original argument)"
                    )
                mutated_targets.add(a.name)

        vmap, emap, spec_emap = {}, {}, {}
        body_mut = _mutated_vars(inl.stmts)
        for (pname, pty, mode), a in zip(inl.params, lifted_args):
            if mode == "const":
                kv = _const_eval_expr(a, cenv)
                if kv is None:
                    raise HLErr(
                        f"{src}: line {call_line}: inline fn `{inl.name}` parameter `const {pname}: {pty}` "
                        f"requires a compile-time constant integer"
                    )
                num_a = Num(kv, call_line)
                emap[pname] = num_a
                spec_emap[pname] = num_a
            elif mode == "var":
                vmap[pname] = a.name
                spec_emap[pname] = a
            elif pty == "bytes":
                if not isinstance(a, Var):
                    raise HLErr(
                        f"{src}: line {call_line}: inline fn `{inl.name}` buffer parameter `{pname}` "
                        f"requires a buffer variable, not a pointer offset expression "
                        f"(pass the base buffer and byte offset as separate arguments)"
                    )
                emap[pname] = a
                spec_emap[pname] = a
            else:
                uses_mut = bool(_used_vars_expr(a) & mutated_targets)
                uses_stack = bool(_used_vars_expr(a) & stk_vars)
                if pname not in body_mut and (
                    isinstance(a, Num) or (
                        isinstance(a, Var)
                        and not uses_mut
                        and (not uses_stack or (not inl.requires and not inl.returns))
                    )
                ):
                    emap[pname] = a
                    spec_emap[pname] = a
                else:
                    tmp_nm = f"{pfx}arg_{pname}"
                    loc_ty = "u64" if pty in ("u32", "number", "word", "counter") else pty
                    # Preserve explicit stack storage when binding a read-only `stack` variable
                    # so `inline fn` never silently un-spills a coder's `stack var` into a register.
                    keep_on_stack = bool(isinstance(a, Var) and uses_stack and pname not in body_mut)
                    pre_stmts.append(LetStmt(tmp_nm, loc_ty, a, pname in body_mut, call_line, on_stack=keep_on_stack))
                    vmap[pname] = tmp_nm
                    # For postcondition `join` (after body), prefer the caller's pure spec expr (e.g. `src[4*g]`)
                    # when none of its variables are mutated or on stack, so `tmp_nm`'s register can be freely recycled!
                    if (not uses_mut) and (not uses_stack) and _expr_to_spec_str(a) is not None:
                        spec_emap[pname] = a
                    else:
                        spec_emap[pname] = Var(tmp_nm, call_line)

        # Strict call-site `requires` check (non-generalizing `CheckStmt` right before expanded body!)
        if inl.requires:
            chk_facts = [_subst_inline_clause(r, vmap, emap) for r in inl.requires]
            pre_stmts.append(CheckStmt(chk_facts, call_line))

        body = _subst_inline_stmts(inl.stmts, vmap, emap, pfx, call_line, spec_emap=spec_emap)
        body = expand_unrolls(body, src, _budget=multi_split_seen["__budget__"], _owner=inl.name)
        body = _expand_hl_inlines(body, hl_inlines, src, depth + 1, seq, cenv, multi_split_seen, arch=arch, stack_vars=stk_vars)

        if dst_info is None:
            return pre_stmts + body

        # Determine if this is a straight-line single trailing `return expr` (zero extra vars/moves!)
        straight_return = (
            len(body) >= 1
            and isinstance(body[-1], ReturnStmt)
            and body[-1].expr is not None
            and not _stmts_has_return(body[:-1])
        )
        n_splits = _count_splits_stmts(body)
        if inl.returns is None and inl.ret_ty in ("u64", "u32", "u8") and n_splits >= 2:
            cur_cnt = multi_split_seen.get(inl.name, 0) + 1
            multi_split_seen[inl.name] = cur_cnt
            if cur_cnt == 2:
                if _stmts_has_wrap(body):
                    multi_split_seen["__errs__"].append(
                        f"{src}: line {call_line}: inline fn `{inl.name}` has {n_splits} branch/select splits with wrapping "
                        f"arithmetic (`+%`/`-%`) and is called multiple times without a `returns <spec_expr>` clause "
                        f"(which multiplies symbolic paths exponentially); make `{inl.name}` a plain `fn` whose contract "
                        f"`returns <spec_expr>` (with `trace depends on nothing` if constant-time) — do not keep it an "
                        f"`inline fn` with `returns`, because wrapping `+%`/`-%` across an inlined `join` leaves mod-2^64 "
                        f"quotients that block the prover"
                    )
                else:
                    multi_split_seen["__errs__"].append(
                        f"{src}: line {call_line}: inline fn `{inl.name}` has {n_splits} branch/select splits and is called "
                        f"multiple times without a `returns <spec_expr>` clause (which multiplies symbolic paths exponentially); "
                        f"make `{inl.name}` a `fn` whose contract `returns <spec_expr>` "
                        f"(or give the `inline fn` that clause: its paths are then merged at a `join` after each use)"
                    )
        needs_auto_join = (
            (not under_nonlinear)
            and inl.returns is not None
            and inl.ret_ty in ("u64", "u32", "u8")
            and n_splits >= 2
        )
        post_join = []
        if dst_info[0] == "return":
            if straight_return and not needs_auto_join:
                return pre_stmts + body[:-1] + [ReturnStmt(body[-1].expr, call_line)]
            ret_var = f"{pfx}ret"
            out_body = _bind_return_body(body, straight_return, ("let", ret_var, inl.ret_ty, False, False), inl.name, call_line)
            if needs_auto_join:
                post_join = _make_auto_join(inl, ret_var, spec_emap, call_line)
            return pre_stmts + out_body + post_join + [ReturnStmt(Var(ret_var, call_line), call_line)]

        dst_var = dst_info[1]
        dst_is_stack = (
            (dst_info[0] == "let" and _is_on_stack(dst_info[4], arch))
            or (dst_info[0] == "assign" and dst_var in stk_vars)
        )
        if needs_auto_join and dst_is_stack:
            ret_var = f"{pfx}ret"
            out_body = _bind_return_body(body, straight_return, ("let", ret_var, inl.ret_ty, False, False), inl.name, call_line)
            post_join = _make_auto_join(inl, ret_var, spec_emap, call_line)
            if dst_info[0] == "let":
                _, nm, ty, mut, on_stk = dst_info
                store_dst = [LetStmt(nm, ty or inl.ret_ty, Var(ret_var, call_line), mut, call_line, on_stack=on_stk)]
            else:
                store_dst = [AssignStmt(dst_var, ":=", Var(ret_var, call_line), call_line)]
            return pre_stmts + out_body + post_join + store_dst
        out_body = _bind_return_body(body, straight_return, dst_info, inl.name, call_line)
        if needs_auto_join:
            post_join = _make_auto_join(inl, dst_var, spec_emap, call_line)
        return pre_stmts + out_body + post_join

    def _bind_return_body(body, straight_return, dst_info, inl_name, call_line):
        if straight_return:
            ret_e = body[-1].expr
            head = body[:-1]
            if dst_info[0] == "let":
                _, nm, ty, mut, on_stk = dst_info
                return head + [LetStmt(nm, ty or hl_inlines[inl_name].ret_ty, ret_e, mut, call_line, on_stack=on_stk)]
            else:
                _, tgt = dst_info
                return head + [AssignStmt(tgt, ":=", ret_e, call_line)]
        if not _stmts_always_return(body):
            raise HLErr(f"{src}: line {call_line}: value-returning inline fn `{inl_name}` does not return on every path")
        if dst_info[0] == "let":
            _, nm, ty, mut, on_stk = dst_info
            decl = [LetStmt(nm, ty or hl_inlines[inl_name].ret_ty, None, True, call_line, on_stack=on_stk)]
            return decl + _rewrite_inline_returns(body, nm, inl_name, call_line, src)
        _, tgt = dst_info
        return _rewrite_inline_returns(body, tgt, inl_name, call_line, src)

    def _make_auto_join(inl, dst_var, spec_emap, call_line):
        ret_s = _subst_inline_clause(inl.returns, {}, spec_emap)
        jfacts = [f"{dst_var} == {ret_s}"]
        for ens in inl.ensures:
            es = _subst_inline_clause(ens, {"result": dst_var}, spec_emap)
            if es:
                jfacts.append(es)
        return [JoinStmt(jfacts, call_line)]

    def _expr_has_inline(e):
        if isinstance(e, Call) and e.name in hl_inlines:
            return True
        return any(_expr_has_inline(ch) for ch in expr_children(e))

    def _lift_expr(e, call_line, cenv, stk_vars):
        """Lift any value-returning `inline fn` calls nested inside `e` into fresh `LetStmt`s."""
        if not _expr_has_inline(e):
            return [], e
        if isinstance(e, Call):
            if e.name in hl_inlines:
                inl = hl_inlines[e.name]
                if inl.ret_ty is None:
                    raise HLErr(
                        f"{src}: line {call_line}: inline fn `{inl.name}` has no return type (`-> ty`) and cannot be used inside an expression"
                    )
                seq[0] += 1
                tmp = f"__inl_{seq[0]}_res"
                pre = _expand_call(e, ("let", tmp, inl.ret_ty, False, False), call_line, cenv, stk_vars)
                return pre, Var(tmp, call_line)
            pre, new_args = [], []
            for a in e.args:
                ap, an = _lift_expr(a, call_line, cenv, stk_vars)
                pre.extend(ap)
                new_args.append(an)
            return pre, Call(e.name, new_args, e.line)
        if isinstance(e, BinOp):
            lp, l = _lift_expr(e.left, call_line, cenv, stk_vars)
            rp, r = _lift_expr(e.right, call_line, cenv, stk_vars)
            if lp and rp and isinstance(l, BinOp):
                seq[0] += 1
                lt = f"__inl_{seq[0]}_bin"
                lp = lp + [LetStmt(lt, None, l, False, e.line)]
                l = Var(lt, e.line)
            return lp + rp, BinOp(e.op, l, r, e.line)
        if isinstance(e, Cmp):
            lp, l = _lift_expr(e.left, call_line, cenv, stk_vars)
            rp, r = _lift_expr(e.right, call_line, cenv, stk_vars)
            return lp + rp, Cmp(e.op, l, r, e.line)
        if isinstance(e, BoolOp):
            if _expr_has_inline(e.right):
                raise HLErr(
                    f"{src}: line {call_line}: use an explicit `if` to keep the `inline fn` call on the "
                    f"right of `{e.op}` guarded (do not hoist it before `{e.op}` if it relies on the left guard)"
                )
            lp, l = _lift_expr(e.left, call_line, cenv, stk_vars)
            return lp, BoolOp(e.op, l, e.right, e.line)
        if isinstance(e, NotOp):
            ep, ex = _lift_expr(e.expr, call_line, cenv, stk_vars)
            return ep, NotOp(ex, e.line)
        if isinstance(e, Select):
            cp, c = _lift_expr(e.cond, call_line, cenv, stk_vars)
            tp, te = _lift_expr(e.then_e, call_line, cenv, stk_vars)
            fp, fe = _lift_expr(e.else_e, call_line, cenv, stk_vars)
            return cp + tp + fp, Select(c, te, fe, e.line)
        if isinstance(e, IndexLoad):
            ip, ix = _lift_expr(e.idx, call_line, cenv, stk_vars)
            return ip, IndexLoad(e.buf, ix, e.width, e.line)
        return [], e

    out = []
    cur_cenv = dict(const_env)
    cur_stk = set(stack_vars)
    mutated = _mutated_vars(stmts)
    for st in stmts:
        if isinstance(st, ExprStmt) and isinstance(st.expr, Call) and st.expr.name in hl_inlines:
            out.extend(_expand_call(st.expr, None, st.line, cur_cenv, cur_stk))
        elif isinstance(st, ExprStmt) and _expr_has_inline(st.expr):
            pre, ex = _lift_expr(st.expr, st.line, cur_cenv, cur_stk)
            out.extend(pre)
            out.append(ExprStmt(ex, st.line))
        elif isinstance(st, LetStmt) and isinstance(st.expr, Call) and st.expr.name in hl_inlines:
            out.extend(_expand_call(st.expr, ("let", st.name, st.ty, st.mutable, st.on_stack), st.line, cur_cenv, cur_stk))
            if _is_on_stack(st.on_stack, arch):
                cur_stk.add(st.name)
        elif isinstance(st, LetStmt) and st.expr is not None:
            pre, ex = _lift_expr(st.expr, st.line, cur_cenv, cur_stk)
            out.extend(pre)
            if (not st.mutable) and st.name not in mutated and st.ty in (None, "u64", "u32", "u8"):
                kv = _const_eval_expr(ex, cur_cenv)
                if kv is not None:
                    cur_cenv[st.name] = kv
            out.append(LetStmt(st.name, st.ty, ex, st.mutable, st.line, on_stack=st.on_stack))
            if _is_on_stack(st.on_stack, arch):
                cur_stk.add(st.name)
        elif isinstance(st, LetStmt):
            if _is_on_stack(st.on_stack, arch):
                cur_stk.add(st.name)
            out.append(st)
        elif isinstance(st, StackDeclStmt):
            if _is_on_stack(st.on_stack, arch):
                cur_stk.update(st.names)
            out.append(st)
        elif isinstance(st, AssignStmt) and st.op == ":=" and isinstance(st.expr, Call) and st.expr.name in hl_inlines:
            out.extend(_expand_call(st.expr, ("assign", st.target), st.line, cur_cenv, cur_stk))
        elif isinstance(st, AssignStmt) and _expr_has_inline(st.expr):
            pre, ex = _lift_expr(st.expr, st.line, cur_cenv, cur_stk)
            out.extend(pre)
            out.append(AssignStmt(st.target, st.op, ex, st.line))
        elif isinstance(st, StoreStmt) and (_expr_has_inline(st.idx) or _expr_has_inline(st.expr)):
            ip, ix = _lift_expr(st.idx, st.line, cur_cenv, cur_stk)
            ep, ex = _lift_expr(st.expr, st.line, cur_cenv, cur_stk)
            out.extend(ip)
            out.extend(ep)
            out.append(StoreStmt(st.buf, ix, st.width, ex, st.line))
        elif isinstance(st, ReturnStmt) and isinstance(st.expr, Call) and st.expr.name in hl_inlines:
            out.extend(_expand_call(st.expr, ("return",), st.line, cur_cenv, cur_stk))
        elif isinstance(st, ReturnStmt) and st.expr is not None and _expr_has_inline(st.expr):
            pre, ex = _lift_expr(st.expr, st.line, cur_cenv, cur_stk)
            out.extend(pre)
            out.append(ReturnStmt(ex, st.line))
        elif isinstance(st, IfStmt):
            cp, c = _lift_expr(st.cond, st.line, cur_cenv, cur_stk)
            out.extend(cp)
            then_nl = under_nonlinear or _cond_is_nonlinear(c)
            else_nl = under_nonlinear or _cond_is_nonlinear(_negate_cond(c))
            out.append(IfStmt(
                c,
                _expand_hl_inlines(st.then_body, hl_inlines, src, depth, seq, cur_cenv, multi_split_seen, arch=arch, stack_vars=cur_stk, under_nonlinear=then_nl),
                _expand_hl_inlines(st.else_body, hl_inlines, src, depth, seq, cur_cenv, multi_split_seen, arch=arch, stack_vars=cur_stk, under_nonlinear=else_nl),
                st.line,
            ))
        elif isinstance(st, WhileStmt):
            if _expr_has_inline(st.cond):
                raise HLErr(
                    f"{src}: line {st.line}: cannot call a value-returning `inline fn` directly in a `while` condition; "
                    f"evaluate it into a `var` before and at the end of the loop"
                )
            out.append(WhileStmt(
                st.cond, st.maintains, st.writes, st.decreases,
                _expand_hl_inlines(st.body, hl_inlines, src, depth, seq, cur_cenv, multi_split_seen, arch=arch, stack_vars=cur_stk, under_nonlinear=False),
                st.line,
            ))
        elif isinstance(st, ForStmt):
            lp, lo = _lift_expr(st.lo, st.line, cur_cenv, cur_stk)
            hp, hi = _lift_expr(st.hi, st.line, cur_cenv, cur_stk)
            out.extend(lp)
            out.extend(hp)
            out.append(ForStmt(
                st.var, lo, hi, st.step, st.unroll, st.maintains, st.writes, st.decreases,
                _expand_hl_inlines(st.body, hl_inlines, src, depth, seq, cur_cenv, multi_split_seen, arch=arch, stack_vars=cur_stk, under_nonlinear=False),
                st.line,
                on_stack=st.on_stack,
            ))
        elif isinstance(st, BlockStmt):
            out.append(BlockStmt(_expand_hl_inlines(st.body, hl_inlines, src, depth, seq, cur_cenv, multi_split_seen, arch=arch, stack_vars=cur_stk, under_nonlinear=under_nonlinear), st.line))
        else:
            out.append(st)
    if top_expand and multi_split_seen.get("__errs__"):
        raise HLErr("\n\n".join(multi_split_seen["__errs__"]))
    return out


def _hoist_nested_calls(stmts, fn_names, src, seq=None):
    """Hoist real `fn` calls nested inside compound expressions into explicit pre-allocation
    `let __call_N := f(...)` bindings in exact left-to-right order.

    Running before `hl_alloc` ensures the register allocator sees the exact live range of
    earlier call results across later calls (zero silent arg-register clobbering, zero hidden
    spills). Calls inside `select(...)` arms or short-circuit `&&`/`||` RHS are rejected cleanly
    because a machine `call`/`bl` cannot execute branchlessly or safely hoist past short-circuiting.
    """
    if seq is None:
        seq = [0]

    def _is_real_call(e):
        return isinstance(e, Call) and _calls_a_fn(e.name, fn_names)

    def _has_real_call(e):
        return _has_real_call_expr(e, fn_names)

    def _hoist_expr(e, in_cond=False, cond_ctx="select"):
        if isinstance(e, Call):
            pre = []
            new_args = []
            for a in e.args:
                ap, na = _hoist_expr(a, in_cond=in_cond, cond_ctx=cond_ctx)
                pre.extend(ap)
                new_args.append(na)
            new_call = Call(e.name, new_args, e.line)
            if _is_real_call(e):
                if in_cond:
                    if cond_ctx == "select":
                        raise HLErr(
                            f"{src}: line {e.line}: cannot call function `{e.name}` inside `select` "
                            f"(bind `let t := {e.name}(...)` before `select` ONLY if `{e.name}`'s preconditions "
                            f"hold on both paths; otherwise use an explicit `if`)"
                        )
                    raise HLErr(
                        f"{src}: line {e.line}: cannot call function `{e.name}` inside {cond_ctx} "
                        f"(use an explicit `if` to keep the call guarded; do not hoist it ahead of {cond_ctx})"
                    )
                tmp = f"__call_{seq[0]}"
                seq[0] += 1
                pre.append(LetStmt(tmp, "u64", new_call, False, e.line))
                return pre, Var(tmp, e.line)
            return pre, new_call
        if isinstance(e, BinOp):
            lp, nl = _hoist_expr(e.left, in_cond=in_cond, cond_ctx=cond_ctx)
            rp, nr = _hoist_expr(e.right, in_cond=in_cond, cond_ctx=cond_ctx)
            return lp + rp, BinOp(e.op, nl, nr, e.line)
        if isinstance(e, IndexLoad):
            ip, ni = _hoist_expr(e.idx, in_cond=in_cond, cond_ctx=cond_ctx)
            return ip, IndexLoad(e.buf, ni, e.width, e.line)
        if isinstance(e, Select):
            cp, nc = _hoist_expr(e.cond, in_cond=in_cond, cond_ctx=cond_ctx)
            tp, nt = _hoist_expr(e.then_e, in_cond=True, cond_ctx="select")
            ep, ne = _hoist_expr(e.else_e, in_cond=True, cond_ctx="select")
            return cp + tp + ep, Select(nc, nt, ne, e.line)
        if isinstance(e, Cmp):
            lp, nl = _hoist_expr(e.left, in_cond=in_cond, cond_ctx=cond_ctx)
            rp, nr = _hoist_expr(e.right, in_cond=in_cond, cond_ctx=cond_ctx)
            return lp + rp, Cmp(e.op, nl, nr, e.line)
        if isinstance(e, BoolOp):
            lp, nl = _hoist_expr(e.left, in_cond=in_cond, cond_ctx=cond_ctx)
            rp, nr = _hoist_expr(e.right, in_cond=True, cond_ctx=f"short-circuit `{e.op}`")
            return lp + rp, BoolOp(e.op, nl, nr, e.line)
        if isinstance(e, NotOp):
            ip, ni = _hoist_expr(e.expr, in_cond=in_cond, cond_ctx=cond_ctx)
            return ip, NotOp(ni, e.line)
        return [], e

    def _hoist_call_args(call):
        pre = []
        new_args = []
        for a in call.args:
            ap, na = _hoist_expr(a)
            pre.extend(ap)
            new_args.append(na)
        return pre, Call(call.name, new_args, call.line)

    out = []
    for st in stmts:
        if isinstance(st, LetStmt) and st.expr is not None:
            if _is_real_call(st.expr):
                pre, nc = _hoist_call_args(st.expr)
                out.extend(pre)
                out.append(LetStmt(st.name, st.ty, nc, st.mutable, st.line, on_stack=st.on_stack))
            elif _has_real_call(st.expr):
                pre, ne = _hoist_expr(st.expr)
                out.extend(pre)
                out.append(LetStmt(st.name, st.ty, ne, st.mutable, st.line, on_stack=st.on_stack))
            else:
                out.append(st)
        elif isinstance(st, AssignStmt):
            if st.op == ":=" and _is_real_call(st.expr):
                pre, nc = _hoist_call_args(st.expr)
                out.extend(pre)
                out.append(AssignStmt(st.target, st.op, nc, st.line))
            elif _has_real_call(st.expr):
                pre, ne = _hoist_expr(st.expr)
                out.extend(pre)
                out.append(AssignStmt(st.target, st.op, ne, st.line))
            else:
                out.append(st)
        elif isinstance(st, ExprStmt):
            if _is_real_call(st.expr):
                pre, nc = _hoist_call_args(st.expr)
                out.extend(pre)
                out.append(ExprStmt(nc, st.line))
            elif _has_real_call(st.expr):
                pre, ne = _hoist_expr(st.expr)
                out.extend(pre)
                out.append(ExprStmt(ne, st.line))
            else:
                out.append(st)
        elif isinstance(st, StoreStmt):
            if _has_real_call(st.idx) or _has_real_call(st.expr):
                ip, ni = _hoist_expr(st.idx)
                ep, ne = _hoist_expr(st.expr)
                out.extend(ip)
                out.extend(ep)
                out.append(StoreStmt(st.buf, ni, st.width, ne, st.line))
            else:
                out.append(st)
        elif isinstance(st, ReturnStmt):
            if st.expr is not None and _is_real_call(st.expr):
                pre, nc = _hoist_call_args(st.expr)
                out.extend(pre)
                out.append(ReturnStmt(nc, st.line))
            elif st.expr is not None and _has_real_call(st.expr):
                pre, ne = _hoist_expr(st.expr)
                out.extend(pre)
                out.append(ReturnStmt(ne, st.line))
            else:
                out.append(st)
        elif isinstance(st, IfStmt):
            cp, nc = _hoist_expr(st.cond) if _has_real_call(st.cond) else ([], st.cond)
            out.extend(cp)
            out.append(IfStmt(
                nc,
                _hoist_nested_calls(st.then_body, fn_names, src, seq),
                _hoist_nested_calls(st.else_body, fn_names, src, seq),
                st.line,
            ))
        elif isinstance(st, WhileStmt):
            if _has_real_call(st.cond):
                raise HLErr(
                    f"{src}: line {st.line}: cannot call a function directly in a `while` condition "
                    f"(evaluate it into a `var` before and at the end of the loop)"
                )
            out.append(WhileStmt(
                st.cond, st.maintains, st.writes, st.decreases,
                _hoist_nested_calls(st.body, fn_names, src, seq),
                st.line,
            ))
        elif isinstance(st, ForStmt):
            lp, nl = _hoist_expr(st.lo) if _has_real_call(st.lo) else ([], st.lo)
            hp, nh = _hoist_expr(st.hi) if _has_real_call(st.hi) else ([], st.hi)
            out.extend(lp)
            out.extend(hp)
            out.append(ForStmt(
                st.var, nl, nh, st.step, st.unroll, st.maintains, st.writes, st.decreases,
                _hoist_nested_calls(st.body, fn_names, src, seq),
                st.line,
                on_stack=st.on_stack,
            ))
        elif isinstance(st, BlockStmt):
            out.append(BlockStmt(_hoist_nested_calls(st.body, fn_names, src, seq), st.line))
        else:
            out.append(st)
    return out



