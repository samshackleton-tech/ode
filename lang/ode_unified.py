#!/usr/bin/env python3
"""Unified `.ode` source parser and extractor (closed per-file namespace).

A unified `.ode` file is the single coder-authored source file type in Ode. It holds:
  - Specification declarations: `const`, `def`, `sequence`, `layout`, `kind`
  - Optional read-only `data` and register-parameterized `inline fn` templates
  - Callable `fn` declarations with their contract clauses right on the `fn` header and one or
    more target implementation blocks `for x86_64` / `for arm64` (with optional per-target
    `needs`, `stack`, and `calling { in ... out = ... preserves ... preserves_vec ... }`).

Every `.ode` file is a closed local namespace (no implicit cross-file flat merging). Every
callable `fn` must carry a contract; contractless `fn` declarations are refused loudly.

From one unified `.ode` file, tools extract:
  - Pure semantic `.spec`/`.ocl` text (zero `calling` blocks, zero register names) for
    `ode_canon.canonicalize` -> the canonical nameless `<52-char-b32>.ocl` contract for Bob.
  - Full verifier spec text (including target `stack`, `needs`, and `calling`) for
    `proof-core/statement.py` and `proof-core/prove.py`.
  - Per-target assembly bodies compiled through `lang/odec.py` into ELF objects.
"""
import difflib, os, re, stat, sys

_FILE_DIGEST_CACHE = {}  # (abs_path, st_mtime_ns, st_size) -> (blake3_b32, raw_bytes)

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _d in (HERE, os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "core")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import ode
import ode_canon
import ode_hl
import odec
import table

TARGETS = ("x86_64", "arm64")


def module_hash_bytes(data):
    """Return the 52-char lowercase RFC 4648 base-32 BLAKE3-256 digest of a `.ode` module's raw bytes."""
    return ode_canon.blake3_b32(data)


def module_hash_file(path):
    """Return the 52-char lowercase RFC 4648 base-32 BLAKE3-256 digest of the `.ode` file at `path`."""
    with open(path, "rb") as f:
        return ode_canon.blake3_b32(f.read())


class UnifiedErr(ValueError):
    pass


def _strip_line_comment(line):
    """Strip `// ...` comment outside double-quoted strings."""
    in_str = False
    for i, ch in enumerate(line):
        if ch == '"' and (i == 0 or line[i - 1] != "\\"):
            in_str = not in_str
        elif not in_str and ch == "/" and i + 1 < len(line) and line[i + 1] == "/":
            return line[:i]
    return line


def _find_matching_brace(text, open_pos, src="<ode>"):
    """Return index of the `}` matching `{` at `open_pos`, skipping `//` comments and strings."""
    assert text[open_pos] == "{"
    depth = 0
    i = open_pos
    n = len(text)
    in_str = False
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    line = text.count("\n", 0, open_pos) + 1
    raise UnifiedErr(f"{src}: line {line}: missing closing `}}`")


def _skip_ws_and_comments(text, pos):
    n = len(text)
    while pos < n:
        if text[pos].isspace():
            pos += 1
        elif text[pos] == "/" and pos + 1 < n and text[pos + 1] == "/":
            nl = text.find("\n", pos)
            pos = n if nl == -1 else nl + 1
        else:
            break
    return pos


def _find_open_brace(text, pos):
    """Find next `{` outside comments and strings, or -1."""
    n = len(text)
    in_str = False
    i = pos
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "{":
            return i
        i += 1
    return -1


def _find_matching_paren(text, open_pos, src="<ode>"):
    assert text[open_pos] == "("
    depth = 0
    i = open_pos
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    line = text.count("\n", 0, open_pos) + 1
    raise UnifiedErr(f"{src}: line {line}: missing closing `)`")


def is_unified(text):
    """Return True if `text` uses the unified `.ode` format (top-level `fn NAME(...)` or top-level
    spec declarations without standalone `contract` blocks).

    Inspects column-0 top-level lines only so indented lines inside legacy `fn ... as "..." { ... }`
    bodies are never misclassified.
    """
    import ode2_parse
    if ode2_parse.is_ode2_source(text):
        return True
    has_unified_fn = False
    has_legacy_fn = False
    has_spec_def = False
    has_contract = False
    for line in text.split("\n"):
        if not line or line[0].isspace() or line.startswith("//"):
            continue
        if re.match(r'^fn\s+[A-Za-z_]\w*\s+as\s+"[^"]+"\s*\{\s*(?://.*)?$', line):
            has_legacy_fn = True
        elif re.match(r'^fn\s+[A-Za-z_]\w*(?:\s+as\s+"[^"]+")?\s*\(', line):
            has_unified_fn = True
        elif re.match(r"^fn\s+[A-Za-z_]\w*\s*\{", line):
            has_unified_fn = True
        elif re.match(r"^inline\s+fn\s+[A-Za-z_]\w*\s*\(", line) and (
            "->" in line
            or re.search(r"\b(?:var|const|u8|u32|u64|u32x4|u32x16|bytes|number|word|counter)\b", line)
        ):
            has_unified_fn = True
        elif re.match(r"^(use|const|def|sequence|layout|kind|lemma)\b", line):
            has_spec_def = True
        elif re.match(r"^contract\b", line):
            has_contract = True
    if has_legacy_fn and not has_unified_fn and not has_spec_def:
        return False
    return has_unified_fn or (has_spec_def and not has_contract)


def _dedent_body(body_text, body_start_line):
    raw_lines = body_text.split("\n")
    start_line = body_start_line
    if raw_lines and not raw_lines[0].strip():
        raw_lines = raw_lines[1:]
        start_line += 1
    if raw_lines and not raw_lines[-1].strip():
        raw_lines = raw_lines[:-1]
    non_empty = [ln for ln in raw_lines if ln.strip()]
    indent = min((len(ln) - len(ln.lstrip(" ")) for ln in non_empty), default=0)
    dedented = [ln[indent:] if len(ln) >= indent else ln.lstrip(" ") for ln in raw_lines]
    return dedented, start_line


_CONTRACT_CLAUSE_RE = re.compile(
    r"^\s*(?:requires|ensures|writes|returns|stack|trace|result|calls|needs|decreases|calling)\b"
)


def _attach_returns_below(clauses_text, bound):
    """Attach `below <bound>` to the `returns` clause (tightening any existing `below K` to `min(K, bound)`)."""
    lines = clauses_text.splitlines()
    start = None
    for i, raw in enumerate(lines):
        if re.match(r"^\s*returns\b", _strip_line_comment(raw)):
            start = i
            break
    if start is None:
        return clauses_text
    depth = 0
    end = start
    for j in range(start, len(lines)):
        code = _strip_line_comment(lines[j])
        if j > start and depth == 0 and _CONTRACT_CLAUSE_RE.match(code):
            break
        for ch in code:
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth = max(0, depth - 1)
        if code.strip():
            end = j
    raw_end = lines[end]
    code_end = _strip_line_comment(raw_end)
    comment_tail = raw_end[len(code_end):]
    stripped = code_end.rstrip()
    m_ex = re.search(r"\bbelow\s+(\d+)\s*$", stripped)
    if m_ex:
        tight = min(int(m_ex.group(1)), bound)
        stripped = stripped[:m_ex.start(1)] + str(tight)
    else:
        stripped = f"{stripped} below {bound}"
    lines[end] = stripped + comment_tail
    return "\n".join(lines)


def _is_contiguous_mask(m):
    """True iff `m` matches `Core.lean`'s `maskSpan` (`0` or `(2^w - 1) * 2^k` with `k + w <= 64`)."""
    if m < 0 or m >= (1 << 64):
        return False
    if m == 0:
        return True
    q = m // (m & -m)
    return (q & (q + 1)) == 0


def _extract_cond_bounds(cond, mutated):
    """Extract conservative `(t_ub, t_lb, f_ub, f_lb)` dicts from simple `x op K` / `&&` guards."""
    from hl_ast import BoolOp, Cmp, Num, Var
    t_ub, t_lb, f_ub, f_lb = {}, {}, {}, {}

    def add_ub(d, nm, v):
        if v >= 0:
            d[nm] = min(d[nm], v) if nm in d else v

    def add_lb(d, nm, v):
        if v >= 0:
            d[nm] = max(d[nm], v) if nm in d else v

    def walk_true(c):
        if isinstance(c, BoolOp) and c.op == "&&":
            walk_true(c.left)
            walk_true(c.right)
        elif isinstance(c, Cmp) and isinstance(c.left, Var) and isinstance(c.right, Num):
            nm, val = c.left.name, c.right.val
            if nm in mutated:
                return
            if c.op == "<=":
                add_ub(t_ub, nm, val)
            elif c.op == "<" and val > 0:
                add_ub(t_ub, nm, val - 1)
            elif c.op == "==":
                add_ub(t_ub, nm, val)
                add_lb(t_lb, nm, val)
            elif c.op == ">=":
                add_lb(t_lb, nm, val)
            elif c.op == ">":
                add_lb(t_lb, nm, val + 1)

    walk_true(cond)
    if isinstance(cond, Cmp) and isinstance(cond.left, Var) and isinstance(cond.right, Num):
        nm, val = cond.left.name, cond.right.val
        if nm not in mutated:
            if cond.op == "<=":
                add_lb(f_lb, nm, val + 1)
            elif cond.op == "<":
                add_lb(f_lb, nm, val)
            elif cond.op == ">":
                add_ub(f_ub, nm, val)
            elif cond.op == ">=" and val > 0:
                add_ub(f_ub, nm, val - 1)
    return t_ub, t_lb, f_ub, f_lb


def _merge_ub(base, extra):
    if not extra:
        return base
    out = dict(base) if base else {}
    for k, v in extra.items():
        out[k] = min(out[k], v) if k in out else v
    return out


def _merge_lb(base, extra):
    if not extra:
        return base
    out = dict(base) if base else {}
    for k, v in extra.items():
        out[k] = max(out[k], v) if k in out else v
    return out


def _infer_expr_ub(e, var_ub, callee_below, param_ub, path_ub=None, path_lb=None, mutated=frozenset()):
    """Conservative static upper bound (inclusive) on an HL scalar expression `e`, aligned with `Core.lean`."""
    from hl_ast import BinOp, Call, IndexLoad, Num, Select, Var
    U64_MAX = (1 << 64) - 1
    if isinstance(e, Num):
        return e.val if 0 <= e.val <= U64_MAX else None
    if isinstance(e, Var):
        u = var_ub.get(e.name)
        if u is None and e.name not in mutated:
            u = param_ub.get(e.name)
        if path_ub and e.name in path_ub:
            pu = path_ub[e.name]
            u = pu if u is None else min(u, pu)
        return u
    if isinstance(e, IndexLoad):
        if e.width == "u8":
            return 255
        if e.width == "u16":
            return 65535
        if e.width == "u32":
            return 0xFFFFFFFF
        return None
    if isinstance(e, BinOp):
        if e.op == "&":
            if isinstance(e.right, Num) and _is_contiguous_mask(e.right.val):
                return e.right.val
            if isinstance(e.left, Num) and _is_contiguous_mask(e.left.val):
                return e.left.val
            return None
        if e.op == "%" and isinstance(e.right, Num) and e.right.val > 0:
            return e.right.val - 1
        if e.op == ">>" and isinstance(e.right, Num) and 0 <= e.right.val < 64:
            lu = _infer_expr_ub(e.left, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            base = lu if lu is not None else U64_MAX
            return base >> e.right.val
        if e.op == "/" and isinstance(e.right, Num) and e.right.val > 0:
            lu = _infer_expr_ub(e.left, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            base = lu if lu is not None else U64_MAX
            return base // e.right.val
        if e.op == "+":
            lu = _infer_expr_ub(e.left, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            ru = _infer_expr_ub(e.right, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            if lu is not None and ru is not None and lu + ru <= U64_MAX:
                return lu + ru
            return None
        if e.op == "-":
            return _infer_expr_ub(e.left, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
        if e.op == "-%" and isinstance(e.left, Var) and isinstance(e.right, Num):
            lb = path_lb.get(e.left.name, 0) if path_lb else 0
            lu = _infer_expr_ub(e.left, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            if lu is not None and lb >= e.right.val and lu >= e.right.val:
                return lu - e.right.val
            return None
        if e.op == "*":
            lu = _infer_expr_ub(e.left, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            ru = _infer_expr_ub(e.right, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            if lu is not None and ru is not None and lu * ru <= U64_MAX:
                return lu * ru
            return None
        if e.op == "<<" and isinstance(e.right, Num) and 0 <= e.right.val < 64:
            lu = _infer_expr_ub(e.left, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            if lu is not None and (lu << e.right.val) <= U64_MAX:
                return lu << e.right.val
            return None
        if e.op == "|":
            lu = _infer_expr_ub(e.left, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            ru = _infer_expr_ub(e.right, var_ub, callee_below, param_ub, path_ub, path_lb, mutated)
            if lu is not None and ru is not None:
                mx = max(lu, ru)
                for lim in (255, 65535, 0xFFFFFFFF):
                    if mx <= lim:
                        return lim
            return None
        return None
    if isinstance(e, Select):
        t_u, t_l, f_u, f_l = _extract_cond_bounds(e.cond, mutated)
        tu = _infer_expr_ub(e.then_e, var_ub, callee_below, param_ub, _merge_ub(path_ub, t_u), _merge_lb(path_lb, t_l), mutated)
        fu = _infer_expr_ub(e.else_e, var_ub, callee_below, param_ub, _merge_ub(path_ub, f_u), _merge_lb(path_lb, f_l), mutated)
        if tu is not None and fu is not None:
            return max(tu, fu)
        return None
    if isinstance(e, Call):
        b = callee_below.get(e.name)
        return (b - 1) if (b is not None and b > 0) else None
    return None


def _infer_fn_ret_below(hl_lines, first_line, raw_params, clauses_text, callee_below, inline_var_pos=None, known_fns=None):
    """Return a conservative exclusive upper bound `B < 2^64` proved at every `return` of a non-recursive HL body, or None."""
    from hl_ast import (
        AssignStmt, BinOp, BlockStmt, BoolOp, Call, CheckStmt, Cmp, ExprStmt,
        ForStmt, HLParser, IfStmt, IndexLoad, JoinStmt, LetStmt, NotOp,
        ReturnStmt, Select, StoreStmt, Var, WhileStmt, parse_param_list,
    )
    try:
        stmts = HLParser(hl_lines, first_line, "<infer>").parse_block_stmts()
    except Exception:
        return None
    params = parse_param_list(raw_params)
    param_ub = {}
    for nm, pty in params:
        if pty == "u8":
            param_ub[nm] = 255
        elif pty == "u32":
            param_ub[nm] = 0xFFFFFFFF
    for m in re.finditer(r"(?m)^\s*requires\s+([A-Za-z_]\w*)\s*(<=|<)\s*(\d+)\s*$", _expand_comma_requires(clauses_text)):
        nm, op, v = m.group(1), m.group(2), int(m.group(3))
        ub = v if op == "<=" else v - 1
        if ub >= 0:
            param_ub[nm] = min(param_ub[nm], ub) if nm in param_ub else ub

    mutated = set()
    loop_mutated = set()
    mut_assigns = {}

    def mark_unknown_mut(nm, in_loop):
        mutated.add(nm)
        if in_loop:
            loop_mutated.add(nm)
        mut_assigns.setdefault(nm, []).append(None)

    def scan_expr(ex, in_loop, standalone_call=False):
        if ex is None:
            return
        if isinstance(ex, Call):
            for a in ex.args:
                scan_expr(a, in_loop)
            if inline_var_pos is not None and ex.name in inline_var_pos:
                for idx in inline_var_pos[ex.name]:
                    if idx < len(ex.args) and isinstance(ex.args[idx], Var):
                        mark_unknown_mut(ex.args[idx].name, in_loop)
            elif standalone_call and (known_fns is None or ex.name not in known_fns):
                for a in ex.args:
                    if isinstance(a, Var):
                        mark_unknown_mut(a.name, in_loop)
        elif isinstance(ex, (BinOp, Cmp, BoolOp)):
            scan_expr(ex.left, in_loop)
            scan_expr(ex.right, in_loop)
        elif isinstance(ex, NotOp):
            scan_expr(ex.expr, in_loop)
        elif isinstance(ex, IndexLoad):
            scan_expr(ex.idx, in_loop)
        elif isinstance(ex, Select):
            scan_expr(ex.cond, in_loop)
            scan_expr(ex.then_e, in_loop)
            scan_expr(ex.else_e, in_loop)

    def find_mut(ss, in_loop=False):
        for st in ss:
            if isinstance(st, LetStmt):
                scan_expr(st.expr, in_loop)
                if st.mutable:
                    mutated.add(st.name)
                    mut_assigns.setdefault(st.name, []).append(st.expr)
            elif isinstance(st, AssignStmt):
                scan_expr(st.expr, in_loop)
                mutated.add(st.target)
                if in_loop:
                    loop_mutated.add(st.target)
                mut_assigns.setdefault(st.target, []).append(st.expr if st.op == ":=" else None)
            elif isinstance(st, ExprStmt):
                scan_expr(st.expr, in_loop, standalone_call=True)
            elif isinstance(st, StoreStmt):
                scan_expr(st.idx, in_loop)
                scan_expr(st.expr, in_loop)
            elif isinstance(st, ReturnStmt):
                scan_expr(st.expr, in_loop)
            elif isinstance(st, IfStmt):
                scan_expr(st.cond, in_loop)
                find_mut(st.then_body, in_loop)
                find_mut(st.else_body, in_loop)
            elif isinstance(st, BlockStmt):
                find_mut(st.body, in_loop)
            elif isinstance(st, (WhileStmt, ForStmt)):
                if isinstance(st, ForStmt):
                    scan_expr(st.lo, in_loop)
                    scan_expr(st.hi, in_loop)
                    mark_unknown_mut(st.var, True)
                else:
                    scan_expr(st.cond, True)
                find_mut(st.body, True)

    find_mut(stmts, False)

    # Non-loop mutated vars whose initializer & every `:=` RHS is statically bounded without relying on mutated vars
    mut_ub = {}
    for nm, exprs in mut_assigns.items():
        if nm in loop_mutated or not exprs or any(ex is None for ex in exprs):
            continue
        ubs = [_infer_expr_ub(ex, {}, callee_below, param_ub, None, None, mutated) for ex in exprs]
        if all(u is not None for u in ubs):
            mut_ub[nm] = max(ubs)

    ret_ubs = []
    failed = [False]

    def walk(ss, vub, pub, plb):
        cur_v = dict(vub)
        cur_pub, cur_plb = dict(pub), dict(plb)
        for st in ss:
            if failed[0]:
                return
            if isinstance(st, LetStmt):
                if st.name in mutated:
                    if st.name in mut_ub:
                        u = mut_ub[st.name]
                        if st.ty == "u8":
                            u = min(u, 255)
                        cur_v[st.name] = u
                    else:
                        cur_v.pop(st.name, None)
                        if st.ty == "u8":
                            cur_v[st.name] = 255
                elif st.expr is not None:
                    u = _infer_expr_ub(st.expr, cur_v, callee_below, param_ub, cur_pub, cur_plb, mutated)
                    if st.ty == "u8":
                        u = 255 if u is None else min(u, 255)
                    if u is not None:
                        cur_v[st.name] = u
                elif st.ty == "u8":
                    cur_v[st.name] = 255
            elif isinstance(st, ReturnStmt):
                if st.expr is None:
                    failed[0] = True
                    return
                u = _infer_expr_ub(st.expr, cur_v, callee_below, param_ub, cur_pub, cur_plb, mutated)
                if u is None:
                    failed[0] = True
                    return
                ret_ubs.append(u)
            elif isinstance(st, JoinStmt):
                # `join` discards unstated path and local-variable facts
                cur_v.clear()
                cur_pub.clear()
                cur_plb.clear()
            elif isinstance(st, IfStmt):
                t_u, t_l, f_u, f_l = _extract_cond_bounds(st.cond, mutated)
                walk(st.then_body, cur_v, _merge_ub(cur_pub, t_u), _merge_lb(cur_plb, t_l))
                walk(st.else_body, cur_v, _merge_ub(cur_pub, f_u), _merge_lb(cur_plb, f_l))
                if st.then_body and isinstance(st.then_body[-1], ReturnStmt) and not st.else_body:
                    cur_pub = _merge_ub(cur_pub, f_u)
                    cur_plb = _merge_lb(cur_plb, f_l)
            elif isinstance(st, BlockStmt):
                walk(st.body, cur_v, cur_pub, cur_plb)
            elif isinstance(st, (WhileStmt, ForStmt)):
                walk(st.body, cur_v, cur_pub, cur_plb)

    walk(stmts, {}, {}, {})
    if failed[0] or not ret_ubs:
        return None
    mx = max(ret_ubs)
    return (mx + 1) if (mx + 1 < (1 << 64)) else None


_SCALAR_PARAM_TYPES = frozenset({"number", "u64", "u32", "u8", "word", "counter", "u32x4", "u32x16"})


def _auto_private_disjoint_clauses(raw_params, clauses_text, extra_clauses, writable_bufs):
    """Return missing `requires disjoint(w, o, 1)` clauses for a private helper's written buffers."""
    if not writable_bufs:
        return []
    buf_params = [
        nm for nm, pty in ode_hl.parse_param_list(raw_params)
        if pty.strip() not in _SCALAR_PARAM_TYPES
    ]
    if len(buf_params) < 2:
        return []
    all_cl = (clauses_text or "") + "\n" + "\n".join(extra_clauses or ())
    have_pairs = set()
    for m in re.finditer(r"\bdisjoint\s*\(([^)]+)\)", all_cl):
        items = [x.strip() for x in m.group(1).split(",") if x.strip()]
        if len(items) >= 3 and re.fullmatch(r"\d+", items[-1]):
            bufs = items[:-1]
            for i in range(len(bufs)):
                for j in range(i + 1, len(bufs)):
                    a, b = bufs[i], bufs[j]
                    have_pairs.add((a, b) if a < b else (b, a))
    added = []
    for w in buf_params:
        if w not in writable_bufs:
            continue
        for o in buf_params:
            if o == w:
                continue
            pair = (w, o) if w < o else (o, w)
            if pair not in have_pairs:
                have_pairs.add(pair)
                added.append(f"requires disjoint({w}, {o}, 1)")
    return added


def _lint_requires_alignment(joined_clauses, fn_rec, src):
    """TOOWTDI parse-time lint: suggest `requires aligned(x, A)` on `x % A == 0` or `(x & (A-1)) == 0`."""
    expanded = _expand_comma_requires(joined_clauses)
    for raw in expanded.splitlines():
        s = _strip_line_comment(raw).strip()
        if not s.startswith("requires "):
            continue
        cond = s[len("requires "):].strip()
        m_mod = (
            re.fullmatch(r"\(?\s*([A-Za-z_]\w*)\s*%\s*(0x[0-9a-fA-F]+|\d+)\s*\)?\s*==\s*0", cond)
            or re.fullmatch(r"0\s*==\s*\(?\s*([A-Za-z_]\w*)\s*%\s*(0x[0-9a-fA-F]+|\d+)\s*\)?", cond)
        )
        if m_mod:
            var, aval = m_mod.group(1), int(m_mod.group(2), 0)
            if aval >= 2 and (aval & (aval - 1)) == 0:
                raise UnifiedErr(
                    f"{src}: line {fn_rec['line']}: in `fn {fn_rec['name']}`, write `requires aligned({var}, {aval})` "
                    f"instead of `{cond}` (Ode uses `aligned(x, A)` for power-of-two alignment)"
                )
        m_and = (
            re.fullmatch(r"\(?\s*([A-Za-z_]\w*)\s*&\s*(0x[0-9a-fA-F]+|\d+)\s*\)?\s*==\s*0", cond)
            or re.fullmatch(r"0\s*==\s*\(?\s*([A-Za-z_]\w*)\s*&\s*(0x[0-9a-fA-F]+|\d+)\s*\)?", cond)
        )
        if m_and:
            var, mval = m_and.group(1), int(m_and.group(2), 0)
            aval = mval + 1
            if aval >= 2 and (aval & (aval - 1)) == 0:
                raise UnifiedErr(
                    f"{src}: line {fn_rec['line']}: in `fn {fn_rec['name']}`, write `requires aligned({var}, {aval})` "
                    f"instead of `{cond}` (Ode uses `aligned(x, A)` for power-of-two alignment)"
                )


def _expand_comma_requires(clauses_text):
    """Allow comma-separated `requires a <= b, b <= c` (splitting only at top-level commas, never inside `(...)`),
    and join continuation lines following a trailing comma on `requires`."""
    raw_lines = clauses_text.splitlines()
    joined = []
    idx = 0
    while idx < len(raw_lines):
        raw = raw_lines[idx]
        s = _strip_line_comment(raw).strip()
        if s.startswith("requires "):
            buf = s
            while buf.endswith(",") and idx + 1 < len(raw_lines):
                nxt = _strip_line_comment(raw_lines[idx + 1]).strip()
                if not nxt or _CONTRACT_CLAUSE_RE.match(nxt):
                    break
                buf = buf + " " + nxt
                idx += 1
            joined.append(buf)
        else:
            joined.append(raw)
        idx += 1
    out = []
    for raw in joined:
        code = _strip_line_comment(raw)
        s = code.strip()
        if s.startswith("requires "):
            rest = s[len("requires "):]
            parts, cur, depth = [], [], 0
            for ch in rest:
                if ch in "([{":
                    depth += 1
                elif ch in ")]}":
                    depth = max(0, depth - 1)
                elif ch == "," and depth == 0:
                    parts.append("".join(cur).strip())
                    cur = []
                    continue
                cur.append(ch)
            parts.append("".join(cur).strip())
            if len(parts) > 1:
                for p in parts:
                    if p:
                        out.append(f"requires {p}")
                continue
        out.append(raw)
    return "\n".join(out)


def _fmt_exports_hint(member, exports):
    """Format an import-member export list cleanly (full list up to 12 names, closest 6 + count above 12)."""
    names = sorted(exports)
    if not names:
        return "(none)"
    if len(names) <= 12:
        return ", ".join(names)
    close = difflib.get_close_matches(member, names, n=6, cutoff=0.35)
    shown = list(close)
    for nm in names:
        if len(shown) >= 6:
            break
        if nm not in shown:
            shown.append(nm)
    rest = len(names) - len(shown)
    return ", ".join(shown) + (f", ... (+{rest} more exports)" if rest > 0 else "")


def _extract_spec_def_names(spec_defs, pretty_names=None):
    """Map every defined specification `def`/`sequence` name to its user-facing display name."""
    out = {}
    pn = pretty_names or {}
    for raw in (spec_defs or ()):
        m = re.match(r"^\s*(?:def|sequence)\s+([A-Za-z_]\w*)\b", str(raw))
        if m:
            nm = m.group(1)
            out[nm] = pn.get(nm, nm)
    return out


def _rewrite_hl_lines(lines, first_line, mod_prefix, mod_exports, uses_map, src):
    """Rewrite `alias.member` references inside a High-Level Ode body (specs, calls, data)."""
    out = []
    for idx, ln in enumerate(lines):
        code = _strip_line_comment(ln)
        comment = ln[len(code):]
        line_no = first_line + idx

        def repl_qual(m):
            alias, member = m.group(1), m.group(2)
            if alias not in uses_map:
                return m.group(0)
            dep = uses_map[alias]
            if member not in dep["exports"]:
                avail = _fmt_exports_hint(member, dep["exports"])
                raise UnifiedErr(
                    f"{src}: line {line_no}: `{alias}.{member}` not found in `{dep['rel']}` (exports: {avail})"
                )
            exp = dep["exports"][member]
            if "target" in exp:
                return exp["target"]
            if exp["kind"] == "fn":
                return dep["prefix"] + exp["symbol"]
            return dep["prefix"] + member

        code = re.sub(r"(?:(?<=\.\.)|(?<!\.))\b([A-Za-z_]\w*)\.([A-Za-z_]\w*)\b", repl_qual, code)
        # Bare `alias(...)` calls to imported compiled contracted libraries (`use alias = "<C52>"`).
        for alias, dep in uses_map.items():
            if dep.get("is_compiled_lib"):
                code = re.sub(
                    rf"(?:(?<=\.\.)|(?<!\.))\b{re.escape(alias)}(?=\s*\()",
                    dep["entry_sym"],
                    code,
                )
        if mod_prefix:
            for nm, exp in mod_exports.items():
                if exp["kind"] in ("fn", "def", "const", "data"):
                    target_nm = mod_prefix + (exp["symbol"] if exp["kind"] == "fn" else nm)
                    code = re.sub(rf"(?:(?<=\.\.)|(?<!\.))\b{re.escape(nm)}\b", target_nm, code)
                elif exp["kind"] == "inline":
                    target_nm = mod_prefix + nm
                    code = re.sub(rf"(?:(?<=\.\.)|(?<!\.))\b{re.escape(nm)}(?=\s*\()", target_nm, code)
        out.append(code + comment)
    return out


def _select_hl_inline_impl(inl_rec, arch, variant=None, needs=()):
    """Pick the best `for <arch>[:variant]` arm of a structured HL `inline fn`."""
    impls = inl_rec["impls"]
    if variant:
        k = f"{arch}:{variant}"
        if k in impls:
            return impls[k]
    for nd in needs:
        k = f"{arch}:{nd}"
        if k in impls:
            return impls[k]
    if arch in impls:
        return impls[arch]
    for im in impls.values():
        if im.get("portable"):
            return im
    return None


class _BoundedNumbers(ode.Numbers):
    """Exact `ode.Numbers` capped at `2^64 - 1` so HL `const` folding shares Ode's single spec
    semantics while rejecting intermediate bignum blowup (`C1 = C0 * C0; ...`)."""
    _CAP = (1 << 64) - 1

    def _fit(self, n):
        if type(n) is not int or n < 0 or n > self._CAP:
            raise ode.Err("const outside u64 range")
        return n

    def plus(self, x, y): return self._fit(ode.Spec.number(x) + ode.Spec.number(y))
    def minus(self, x, y): return self._fit(super().minus(x, y))
    def mul(self, x, y): return self._fit(super().mul(x, y))
    def div(self, x, y): return self._fit(super().div(x, y))
    def mod(self, x, y): return self._fit(super().mod(x, y))


def _extract_scalar_consts(spec_defs):
    """Return `{name: u64_int}` for scalar integer `const NAME = EXPR` declarations in `spec_defs`,
    parsed and evaluated via `kcheck/ode.py` itself with a `u64` bound on every intermediate."""
    out = {}
    sp = ode.Spec.__new__(ode.Spec)
    sp.consts, sp.fns, sp.seqs = {}, {}, {}
    sp.fuel, sp.deep, sp.turns = 256, 0, 0
    sp.fn_cache, sp.seq_cache = {}, {}
    nums = _BoundedNumbers()
    for raw in (spec_defs or ()):
        s = raw.strip() if isinstance(raw, str) else ""
        if not re.match(r"^const\s+[A-Za-z_]\w*\s*=", s):
            continue
        try:
            raw_consts, _, _ = ode.Parser(s + "\n").file()
        except ode.Err:
            continue
        for cname, expr in raw_consts.items():
            try:
                val = sp.eval(nums, expr, {})
            except (ode.Err, ode.Fails, ZeroDivisionError, RecursionError):
                continue
            if type(val) is int and 0 <= val < (1 << 64):
                sp.consts[cname] = val
                out[cname] = val
    return out


def _demangle_pretty(text, pretty_names):
    """Replace internal flattened module prefixes (`m1__foo`) with source aliases (`alias.foo`)."""
    if not text or not pretty_names or not re.search(r"\bm\d+__", text):
        return text
    keys = sorted(pretty_names.keys(), key=len, reverse=True)
    pat = re.compile(r"\b(?:" + "|".join(re.escape(k) for k in keys) + r")\b")
    return pat.sub(lambda m: pretty_names[m.group(0)], text)


def _lower_all_hl(fns, data, src, c_abi_fn=None, inlines=(), hl_inlines=(), own=None, file_consts=None, pretty_names=None, spec_def_names=None):
    """Lower every High-Level Ode implementation block deterministically into `odec` assembly + `hl_meta`,
    giving every `fn` (including `use`-imported top-level functions) Ode's fast calling convention
    with auto-derived exact `preserves` by default; only `c_abi_fn` (when packing for C FFI) uses C ABI.
    `own`: the names of the functions written in the source itself (None: all of `fns` are)."""
    fn_names = {f["name"] for f in fns} | {f["symbol"] for f in fns}
    data_by_arch = {}
    for darch, dname, _ in data:
        for a in (TARGETS if darch is None else (darch,)):
            data_by_arch.setdefault(a, set()).add(dname)
    legacy_hl_inlines_by_arch = {a: {} for a in TARGETS}
    for iarch, raw_inl, lno in inlines:
        if not ode_hl.is_hl_inline(raw_inl):
            continue
        try:
            parsed_inl = ode_hl.parse_hl_inline(raw_inl, lno, src)
        except ode_hl.HLErr as exc:
            raise UnifiedErr(str(exc)) from exc
        for a in (TARGETS if iarch is None else (iarch,)):
            legacy_hl_inlines_by_arch[a][parsed_inl.name] = parsed_inl

    def _hl_inlines_for(arch, variant, impl_needs):
        out = dict(legacy_hl_inlines_by_arch.get(arch, {}))
        for inl_rec in hl_inlines:
            im = _select_hl_inline_impl(inl_rec, arch, variant=variant, needs=impl_needs)
            if im is None:
                continue
            try:
                out[inl_rec["name"]] = ode_hl.build_hl_inline(
                    inl_rec["name"],
                    inl_rec["raw_params_text"],
                    inl_rec["ret_ty"],
                    inl_rec["clauses_text"],
                    im["lines"],
                    im["first_line"],
                    inl_rec["line"],
                    src=src,
                )
            except ode_hl.HLErr as exc:
                raise UnifiedErr(str(exc)) from exc
        return out
    # Every function called by another function (in this file OR across `use`-imported modules) gets
    # Ode's fast calling convention with exact `preserves`; `c_abi_fn` uses pure C ABI at the FFI boundary.
    called_by_other = set()
    callees_of = {}
    for f in fns:
        all_txt = "\n".join("\n".join(im["lines"]) for im in f["impls"].values())
        callees_of[f["name"]] = []
        for g in fns:
            if g["name"] != f["name"] and (
                re.search(rf"\b{re.escape(g['name'])}\s*\(", all_txt)
                or re.search(rf"\b{re.escape(g['symbol'])}\s*\(", all_txt)
            ):
                called_by_other.add(g["name"])
                callees_of[f["name"]].append(g)
    # A function is lowered after the functions it calls, whatever order they are written in: its `stack`,
    # the registers it saves and its `needs` come from what its callees were lowered to. Depth first, the
    # functions and each one's callees taken in the order written, so a source written callees first is
    # lowered in the order written. (In a ring of calls, which the statement refuses, the function met
    # first comes last.) `fns` itself keeps the order written: it is the order of the object's functions.
    lowering_order, met = [], set()

    def after_its_callees(f):
        if f["name"] in met:
            return
        met.add(f["name"])
        for g in callees_of[f["name"]]:
            after_its_callees(g)
        lowering_order.append(f)

    for f in fns:
        after_its_callees(f)
    def _is_priv(fn_r):
        return (fn_r["name"] != c_abi_fn) if c_abi_fn is not None else (fn_r["name"] in called_by_other)

    callee_clobbers = {a: {} for a in TARGETS}
    callee_arg_regs = {a: {} for a in TARGETS}
    callee_param_names = {}
    for fn_rec in fns:
        is_priv = _is_priv(fn_rec)
        raw_p = fn_rec.get("raw_params_text", fn_rec["params_text"])
        plist = ode_hl.parse_param_list(raw_p)
        pnames = [p[0] for p in plist]
        callee_param_names[fn_rec["name"]] = pnames
        callee_param_names[fn_rec["symbol"]] = pnames
        nparams = len(plist)
        for a in TARGETS:
            c_regs = ode_hl.ARM_ARGS if a == "arm64" else ode_hl.X86_ARGS
            p_regs = ode_hl.ARM_PRIVATE_ARGS if a == "arm64" else ode_hl.X86_PRIVATE_ARGS
            if is_priv and nparams > len(c_regs) and nparams <= len(p_regs):
                aregs = p_regs[:nparams]
                callee_arg_regs[a][fn_rec["name"]] = aregs
                callee_arg_regs[a][fn_rec["symbol"]] = aregs
    callee_stack = {a: {} for a in TARGETS}
    callee_sym_stack = {a: {} for a in TARGETS}
    callee_needs = {a: {} for a in TARGETS}
    callee_ret_below = {}
    callee_sym_to_name = {f["symbol"]: f["name"] for f in fns}
    for f in fns:
        callee_sym_to_name[f["name"]] = f["name"]

    def _is_bare_call_or_no_call(expr_s):
        """Return True if `expr_s` is either a single top-level `def` call `f(args)` or has no `def` call.
        Compound expressions mixing `def` calls with `+`/`*`/`%` are excluded so `place` never forces
        opening unheld `def`s on entry."""
        s = expr_s.strip()
        while s.startswith("(") and s.endswith(")"):
            depth = 0
            wraps = True
            for i, ch in enumerate(s):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and i < len(s) - 1:
                        wraps = False
                        break
            if wraps and depth == 0:
                s = s[1:-1].strip()
            else:
                break
        if "(" not in s:
            return True
        m_call = re.match(r"^([A-Za-z_]\w*)\s*\(", s)
        if not m_call or m_call.group(1) in ("if", "select"):
            return False
        depth = 0
        for i in range(m_call.end() - 1, len(s)):
            ch = s[i]
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    return i == len(s) - 1
        return False

    callee_ret_specs = {}
    for f in fns:
        f_clauses = f["clauses_text"]
        if re.search(r"(?m)^\s*(?:ensures|writes)\b", f_clauses):
            continue
        m_ret = re.search(r"(?m)^\s*returns\s+(.+)$", f_clauses)
        if not m_ret:
            continue
        raw_ret = m_ret.group(1).strip()
        below_val = None
        m_bel = re.search(r"\s+below\s+(\d+)\s*$", raw_ret)
        if m_bel:
            below_val = int(m_bel.group(1))
            ret_expr = raw_ret[:m_bel.start()].strip()
        else:
            ret_expr = raw_ret
        if re.search(r"\bresult\b", ret_expr):
            continue
        f_pnames = [nm for nm, _ in ode_hl.parse_param_list(f.get("raw_params_text", f["params_text"]))]
        ok_expr = ret_expr if _is_bare_call_or_no_call(ret_expr) else None
        if ok_expr is not None or below_val is not None:
            entry = (f_pnames, ok_expr, below_val)
            callee_ret_specs[f["name"]] = entry
            callee_ret_specs[f["symbol"]] = entry
    # the functions that are not lowered, nor lowered with declarations moved to the stack: what calls one of
    # them is lowered as if it changed every register
    not_lowered = {a: set() for a in TARGETS}
    # A refusal of a body written for both machines is kept with the body, for the machine it is of (`hl_err`).
    # One of a body written for one machine is raised: here are those, raised when every function has been
    # looked at, so that such a body's refusal too comes with those of the other functions.
    raised = []
    for fn_rec in lowering_order:
        if fn_rec.get("compiled_lib") is not None:
            # Already compiled & audited under standard C ABI: populate callee clobbers, stack, needs.
            cl_txt = fn_rec["clauses_text"]
            lib_needs = set(re.findall(r"(?m)^\s*needs\s+([A-Za-z0-9_]+)", cl_txt))
            m_stk = re.search(r"(?m)^\s*stack\s+(.+)$", cl_txt)
            stk_expr = m_stk.group(1).strip() if m_stk else "0"
            lib_pnames = [nm for nm, _ in ode_hl.parse_param_list(fn_rec["params_text"])]
            for a in TARGETS:
                # C ABI callee preserves only standard callee-saved regs; all others may be clobbered.
                c_pres = set(ode_hl.ARM_CALLEE_SAVED if a == "arm64" else ode_hl.X86_CALLEE_SAVED)
                all_r = set(
                    (ode_hl.ARM_ARGS + ode_hl.ARM_SCRATCH + ode_hl.ARM_CALLER_POOL + ode_hl.ARM_CALLEE_SAVED)
                    if a == "arm64"
                    else (ode_hl.X86_ARGS + ode_hl.X86_SCRATCH + ode_hl.X86_CALLER_POOL + ode_hl.X86_CALLEE_SAVED)
                )
                clob = all_r - c_pres
                callee_clobbers[a][fn_rec["name"]] = clob
                callee_clobbers[a][fn_rec["symbol"]] = clob
                callee_needs[a][fn_rec["name"]] = set(lib_needs)
                callee_needs[a][fn_rec["symbol"]] = set(lib_needs)
                if re.fullmatch(r"\d+", stk_expr):
                    callee_stack[a][fn_rec["name"]] = int(stk_expr)
                    callee_stack[a][fn_rec["symbol"]] = int(stk_expr)
                else:
                    callee_sym_stack[a][fn_rec["name"]] = (lib_pnames, stk_expr)
                    callee_sym_stack[a][fn_rec["symbol"]] = (lib_pnames, stk_expr)
            continue
        has_fn_stack = bool(re.search(r"(?m)^\s*stack\b", fn_rec["clauses_text"]))
        has_fn_decreases = bool(re.search(r"(?m)^\s*decreases\b", fn_rec["clauses_text"]))
        raw_params = fn_rec.get("raw_params_text", fn_rec["params_text"])
        fn_param_names = [nm for nm, _ in ode_hl.parse_param_list(raw_params)]
        fn_writable_bufs = set(re.findall(r"(?m)^\s*(?:ensures|writes)\s+([A-Za-z_]\w*)\b", fn_rec["clauses_text"]))
        for key, im in fn_rec["impls"].items():
            if not im.get("hl"):
                continue
            arch = im["arch"]
            has_impl_stack = any(re.match(r"^\s*stack\b", ec) for ec in im["extra_clauses"])
            has_impl_decreases = any(re.match(r"^\s*decreases\b", ec) for ec in im["extra_clauses"])
            explicit_stack = has_fn_stack or has_impl_stack
            pre_stk_exprs = [m.group(1).strip() for ec in im["extra_clauses"] for m in [re.match(r"^\s*stack\s+(.+)$", ec)] if m]
            if not pre_stk_exprs:
                pre_stk_exprs = [m.group(1).strip() for m in re.finditer(r"(?m)^\s*stack\s+(.+)$", fn_rec["clauses_text"])]
            const_stk_budget = int(pre_stk_exprs[-1]) if (pre_stk_exprs and re.fullmatch(r"\d+", pre_stk_exprs[-1])) else None
            impl_writable = set(fn_writable_bufs)
            for ec in im["extra_clauses"]:
                impl_writable.update(re.findall(r"^\s*(?:ensures|writes)\s+([A-Za-z_]\w*)\b", ec))
            impl_needs = set(re.findall(r"(?m)^\s*needs\s+([A-Za-z0-9_]+)", fn_rec["clauses_text"]))
            for ec in im["extra_clauses"]:
                impl_needs.update(re.findall(r"(?m)^\s*needs\s+([A-Za-z0-9_]+)", ec))
            is_priv_fn = _is_priv(fn_rec)
            if is_priv_fn and impl_writable:
                extra_dj = _auto_private_disjoint_clauses(
                    raw_params, fn_rec["clauses_text"], im["extra_clauses"], impl_writable,
                )
                if extra_dj:
                    im["extra_clauses"] = list(im["extra_clauses"]) + extra_dj

            def lower(on_stack=()):
                _im_pres_all = bool(im.get("preserves_all") or fn_rec.get("preserves_all") or (
                    isinstance(im.get("calling_text"), str) and "preserves_all" in im["calling_text"]
                ))
                _has_ret = bool(re.search(r"(?m)^\s*returns\b", fn_rec["clauses_text"]))
                return ode_hl.lower_hl_block(
                    fn_rec["name"], raw_params, im["lines"], im["first_line"], arch,
                    src=src, fn_names=fn_names, data_names=data_by_arch.get(arch, set()),
                    explicit_stack=explicit_stack,
                    callee_clobbers=callee_clobbers.get(arch),
                    needs=impl_needs,
                    hl_inlines=_hl_inlines_for(arch, im.get("variant"), impl_needs),
                    writable_bufs=impl_writable,
                    allow_private_args=is_priv_fn,
                    callee_arg_regs=callee_arg_regs.get(arch),
                    callee_param_names=callee_param_names,
                    callee_ret_specs=callee_ret_specs,
                    stack_budget=const_stk_budget,
                    on_stack=on_stack,
                    fn_line=fn_rec["line"],
                    file_consts=file_consts,
                    spec_def_names=spec_def_names,
                    preserves_all=_im_pres_all,
                    has_return=_has_ret,
                )

            # A function with a variable that has no register is lowered on, with one declaration after
            # another taken as on the stack, so that its refusal says every one of them at once and what to
            # write (`ode_hl.without_a_register`). `first` is that first refusal, `moved` the declarations.
            first, moved, without = None, [], ""
            try:
                res = lower()
            except ode_hl.HLErr as exc:
                first, then, res = exc, exc, None
                if getattr(first, "no_register", None) is not None:
                    moved, res, then = ode_hl.without_a_register(first, lower)
                    # (a function it calls that is not lowered is taken to change every register)
                    without = "".join(
                        f"\n  (this was worked out without `{g['name']}`, which does not compile yet: "
                        f"it may change once `{g['name']}` does)"
                        for g in callees_of[fn_rec["name"]] if g["name"] in not_lowered[arch])
                if res is None:
                    im["hl_err"] = (ode_hl.say_without_a_register(first, moved, then) + without
                                    if getattr(first, "no_register", None) is not None else str(first))
                    not_lowered[arch].update((fn_rec["name"], fn_rec["symbol"]))
                    if not im.get("portable"):
                        raised.append(im)
                    continue

            def account(im, res):
                """What follows the lowering of the function (`res`): its `needs`, its `stack` and the registers
                it keeps, for its contract and for the functions that call it."""
                if res.get("self_call_line") is not None and not (has_fn_decreases or has_impl_decreases):
                    err_msg = (
                        f"{src}: line {res['self_call_line']}: recursive fn `{fn_rec['name']}` calls itself without a "
                        f"`decreases <param>` clause in its contract (add `decreases <numeric_param>` or rewrite as a `while` loop)"
                    )
                    im["hl_err"] = err_msg
                    if not im.get("portable"):
                        raised.append(im)
                    return
                im["hl_lines"] = list(im["lines"])
                im["lines"] = res["lines"]
                im["hl_meta"] = res
                # Auto-infer `needs` from the actual instruction table encoding ways selected by the assembler,
                # plus transitive `needs` of any called functions in this `.ode` graph (both x86_64 and arm64).
                tab_path = os.path.join(ROOT, "arm64", "arm64.tab") if arch == "arm64" else os.path.join(ROOT, "core", "x86.tab")
                feats = table.features(tab_path)
                needed = set(odec._asm_mod(arch).needed_features(res["lines"]))
                for ln in res["lines"]:
                    mc = re.match(r"^\s*(?:call|bl|jmp|b)\s+([A-Za-z_]\w*)$", ln)
                    if mc and mc.group(1) in callee_needs[arch]:
                        needed.update(callee_needs[arch][mc.group(1)])
                extra_words = table.minimal_needs(feats, needed, have=impl_needs)
                if extra_words:
                    im["extra_clauses"] = list(im["extra_clauses"]) + [f"needs {w}" for w in extra_words]
                    impl_needs.update(extra_words)
                callee_needs[arch][fn_rec["name"]] = set(impl_needs)
                callee_needs[arch][fn_rec["symbol"]] = set(impl_needs)
                # Record symbolic `stack` formula if declared explicitly (e.g. `stack 64 + 64 * rem`)
                raw_stk_exprs = [m.group(1).strip() for ec in im["extra_clauses"] for m in [re.match(r"^\s*stack\s+(.+)$", ec)] if m]
                if not raw_stk_exprs:
                    raw_stk_exprs = [m.group(1).strip() for m in re.finditer(r"(?m)^\s*stack\s+(.+)$", fn_rec["clauses_text"])]
                sym_stk_expr = raw_stk_exprs[-1] if (raw_stk_exprs and not re.fullmatch(r"\d+", raw_stk_exprs[-1])) else None
                # Compute transitive stack budget across called functions in this `.ode` graph.
                # Normal calls (`call`/`bl`) sit below this function's frame + call slot (`res["total_stack"]`);
                # tail calls (`jmp`/`b`) run after epilogue (`max(res["total_stack"], callee_stack)`).
                max_call_callee_stk = 0
                max_call_callee_name = None
                max_tail_callee_stk = 0
                max_tail_callee_name = None
                inferred_sym_stks = []
                hl_joined = "\n".join(im["hl_lines"])
                for ln in res["lines"]:
                    mc = re.match(r"^\s*(call|bl|jmp|b)\s+([A-Za-z_]\w*)$", ln)
                    if not mc:
                        continue
                    op_c, cname = mc.group(1), mc.group(2)
                    if cname in callee_stack[arch]:
                        cstk = callee_stack[arch][cname]
                        cdisp = callee_sym_to_name.get(cname, cname)
                        if op_c in ("jmp", "b"):
                            if cstk > max_tail_callee_stk:
                                max_tail_callee_stk = cstk
                                max_tail_callee_name = cdisp
                        else:
                            if cstk > max_call_callee_stk:
                                max_call_callee_stk = cstk
                                max_call_callee_name = cdisp
                    if cname in callee_sym_stack[arch]:
                        c_params, c_expr = callee_sym_stack[arch][cname]
                        # Try substituting call-site argument into callee's symbolic stack formula
                        for cm in re.finditer(rf"\b{re.escape(cname)}\s*\(([^)]*)\)", hl_joined):
                            cargs = [a.strip() for a in cm.group(1).split(",")]
                            if len(cargs) == len(c_params):
                                sub_e = c_expr
                                for cp, ca in zip(c_params, cargs):
                                    if re.fullmatch(r"[A-Za-z_]\w*|\d+", ca):
                                        sub_e = re.sub(rf"\b{re.escape(cp)}\b", ca, sub_e)
                                # Keep only if every identifier in `sub_e` is a parameter of this caller!
                                ids_left = set(re.findall(r"\b[A-Za-z_]\w*\b", sub_e))
                                if ids_left <= set(fn_param_names):
                                    inferred_sym_stks.append(sub_e)
                local_stk = res.get("local_stack", res["total_stack"])
                eff_stack = max(res["total_stack"] + max_call_callee_stk, max_tail_callee_stk)
                dec_exprs = [m.group(1).strip() for ec in im["extra_clauses"] for m in [re.match(r"^\s*decreases\s+(.+)$", ec)] if m]
                if not dec_exprs:
                    dec_exprs = [m.group(1).strip() for m in re.finditer(r"(?m)^\s*decreases\s+(.+)$", fn_rec["clauses_text"])]
                dec_var = dec_exprs[-1] if (dec_exprs and dec_exprs[-1] in fn_param_names) else None
                is_priv_helper = _is_priv(fn_rec)
                res["local_stack"] = local_stk
                res["eff_stack"] = eff_stack
                res["max_call_callee_stk"] = max_call_callee_stk
                res["dec_var"] = dec_var
                res["is_priv"] = is_priv_helper
                res["total_stack"] = eff_stack
                if sym_stk_expr is not None:
                    callee_sym_stack[arch][fn_rec["name"]] = (fn_param_names, sym_stk_expr)
                    callee_sym_stack[arch][fn_rec["symbol"]] = (fn_param_names, sym_stk_expr)
                    # Verify that the unconditional prologue/frame (`local_stk`) fits the base constant
                    # of a non-negative linear symbolic stack formula (e.g. `stack 64 + 64 * depth` at `depth == 0`)
                    # unless a `requires` clause gives a positive lower bound on one of its variables.
                    if re.fullmatch(r"[A-Za-z0-9_+\s*]+", sym_stk_expr):
                        sym_vars = set(re.findall(r"\b[A-Za-z_]\w*\b", sym_stk_expr))
                        all_reqs = fn_rec["clauses_text"] + "\n" + "\n".join(im["extra_clauses"])
                        has_pos_lb = any(
                            re.search(rf"\b{re.escape(v)}\s*(?:>=|>)\s*[1-9]|\b[1-9]\d*\s*(?:<=|<)\s*{re.escape(v)}\b", all_reqs)
                            for v in sym_vars
                        )
                        if not has_pos_lb:
                            base_const = 0
                            for term in sym_stk_expr.split("+"):
                                t = term.strip()
                                if re.fullmatch(r"\d+", t):
                                    base_const += int(t)
                            if local_stk > base_const:
                                if res.get("self_call_line") is not None and dec_var is not None:
                                    cal_note = f" + callees {max_call_callee_stk} B = {eff_stack} B base" if max_call_callee_stk else f" ({eff_stack} B base)"
                                    omit_note = " or omit `stack` on this private helper to auto-compute" if is_priv_helper else ""
                                    im["hl_err"] = (
                                        f"{src}: fn `{fn_rec['name']}` ({arch}): lowered prologue/frame stack usage is {local_stk} bytes, "
                                        f"exceeding base {base_const} of explicit `stack {sym_stk_expr}` when recursive measure is 0 "
                                        f"(local frame {local_stk} B{cal_note}, plus {local_stk} B per recursive call — direct self-recursion "
                                        f"uses `call`/`bl`, not a tail jump; use `stack {eff_stack} + {local_stk} * {dec_var}`{omit_note})"
                                    )
                                else:
                                    im["hl_err"] = (
                                        f"{src}: fn `{fn_rec['name']}` ({arch}): lowered prologue/frame stack usage is {local_stk} bytes, "
                                        f"exceeding base {base_const} of explicit `stack {sym_stk_expr}` when recursive measure is 0; "
                                        f"raise the base constant (e.g. `stack {eff_stack} + ...`) or reduce live registers/stack vars"
                                    )
                elif inferred_sym_stks and not explicit_stack:
                    base_sym = inferred_sym_stks[0]
                    # The callee's formula with this function's own frame added to its number: `NUMBER + ...`, the
                    # one shape the statement reads (`stack_lin_spec`, `stack_bits_spec`).
                    m_num = re.fullmatch(r"(\d+)\s*\+\s*(.+)", base_sym)
                    if res["total_stack"] > 0 and m_num:
                        full_sym = f"{res['total_stack'] + int(m_num.group(1))} + {m_num.group(2)}"
                    else:
                        full_sym = f"{res['total_stack']} + {base_sym}" if res["total_stack"] > 0 else base_sym
                    im["extra_clauses"] = list(im["extra_clauses"]) + [f"stack {full_sym}"]
                    callee_sym_stack[arch][fn_rec["name"]] = (fn_param_names, full_sym)
                    callee_sym_stack[arch][fn_rec["symbol"]] = (fn_param_names, full_sym)
                elif res.get("self_call_line") is not None and not explicit_stack and dec_var is not None:
                    auto_sym = f"{eff_stack} + {local_stk} * {dec_var}" if local_stk > 0 else f"{eff_stack}"
                    im["extra_clauses"] = list(im["extra_clauses"]) + [f"stack {auto_sym}"]
                    if local_stk > 0:
                        callee_sym_stack[arch][fn_rec["name"]] = (fn_param_names, auto_sym)
                        callee_sym_stack[arch][fn_rec["symbol"]] = (fn_param_names, auto_sym)
                    else:
                        callee_stack[arch][fn_rec["name"]] = eff_stack
                        callee_stack[arch][fn_rec["symbol"]] = eff_stack
                else:
                    stk_vals = [int(s) for s in raw_stk_exprs if re.fullmatch(r"\d+", s)]
                    # Callers are verified against this callee's declared contract `stack` (not a smaller lowered frame)!
                    contract_stk = max(eff_stack, stk_vals[-1]) if (explicit_stack and stk_vals) else eff_stack
                    callee_stack[arch][fn_rec["name"]] = contract_stk
                    callee_stack[arch][fn_rec["symbol"]] = contract_stk
                    if not explicit_stack:
                        im["extra_clauses"] = list(im["extra_clauses"]) + [f"stack {eff_stack}"]
                    elif stk_vals and eff_stack > stk_vals[-1]:
                        bd = res.get("stack_breakdown") or {}
                        bd_parts = []
                        if bd.get("callee_saved_bytes"):
                            bd_parts.append(f"callee-saves {bd['callee_saved_bytes']} B")
                        if bd.get("buf_bytes"):
                            bd_parts.append(f"local bufs {bd['buf_bytes']} B")
                        if bd.get("stack_var_bytes"):
                            bd_parts.append(f"stack vars {bd['stack_var_bytes']} B")
                        if bd.get("align_and_call_bytes"):
                            bd_parts.append(f"align/call-slot {bd['align_and_call_bytes']} B")
                        if max_call_callee_stk:
                            via = f" (via `{max_call_callee_name}`)" if max_call_callee_name else ""
                            bd_parts.append(f"callees {max_call_callee_stk} B{via}")
                        elif max_tail_callee_stk > res["total_stack"] and max_tail_callee_name:
                            bd_parts.append(f"tail callee `{max_tail_callee_name}` {max_tail_callee_stk} B")
                        bd_str = f" (breakdown: {' + '.join(bd_parts)} = {eff_stack} B, over by {eff_stack - stk_vals[-1]} B)" if bd_parts else ""
                        only_callee_saves = (
                            bool(bd.get("callee_saved_bytes"))
                            and not bd.get("buf_bytes")
                            and not bd.get("stack_var_bytes")
                            and not max_call_callee_stk
                        )
                        if not is_priv_helper:
                            if only_callee_saves:
                                cs_n = bd["callee_saved_bytes"] // 8
                                stk_hint = (
                                    f"callee-saves push {bd['callee_saved_bytes']} B ({cs_n} callee-saved register(s)) because too many scalars are live simultaneously "
                                    f"(exceeding caller-saved registers); reduce live registers by {cs_n} to fit `stack {stk_vals[-1]}` "
                                    f"(changing `stack` on an entry contract changes its contract ID)"
                                )
                            else:
                                stk_hint = (
                                    f"reduce simultaneously live `stack var`s / local `buf` bytes / callee-saved registers to fit `stack {stk_vals[-1]}` "
                                    f"(changing `stack` on an entry contract changes its contract ID; private helpers can omit `stack` to auto-compute)"
                                )
                        else:
                            stk_hint = f"omit `stack` on this helper to auto-compute or raise to `stack {eff_stack}`"
                        im["stack_over"] = (eff_stack, stk_vals[-1])
                        im["hl_err"] = (
                            f"{src}: fn `{fn_rec['name']}` ({arch}): lowered stack usage is {eff_stack} bytes, "
                            f"exceeding explicit `stack {stk_vals[-1]}`{bd_str}; {stk_hint}"
                        )
                # Attach Ode's fast calling convention (`preserves ...`) to every called/imported `fn`
                # (never on the explicit `--c-abi` FFI entry function).
                has_ret = bool(re.search(r"(?m)^\s*returns\b", fn_rec["clauses_text"]))
                auto_call = ode_hl._build_auto_calling(
                    ode_hl.parse_param_list(raw_params), arch, res["clobbered"], has_return=has_ret,
                    arg_regs=res.get("arg_regs"),
                )
                if (
                    is_priv_helper
                    and (im["calling_text"] is None or "preserves_all" in str(im["calling_text"]))
                    and auto_call
                ):
                    im["calling_text"] = auto_call
                    callee_clobbers[arch][fn_rec["name"]] = res["clobbered"]
                    callee_clobbers[arch][fn_rec["symbol"]] = res["clobbered"]
                    if res.get("arg_regs"):
                        callee_arg_regs[arch][fn_rec["name"]] = list(res["arg_regs"])
                        callee_arg_regs[arch][fn_rec["symbol"]] = list(res["arg_regs"])

            if first is None:
                account(im, res)
                if "hl_meta" not in im:
                    not_lowered[arch].update((fn_rec["name"], fn_rec["symbol"]))
                elif (
                    _is_priv(fn_rec)
                    and res.get("self_call_line") is None
                    and re.search(r"(?m)^\s*returns\b", fn_rec["clauses_text"])
                    and not fn_rec.get("_ret_below_inferred")
                ):
                    m_ex = re.search(r"\bbelow\s+(\d+)\b", fn_rec["clauses_text"])
                    cur_b = int(m_ex.group(1)) if m_ex else None
                    if cur_b is not None:
                        callee_ret_below[fn_rec["name"]] = cur_b
                        callee_ret_below[fn_rec["symbol"]] = cur_b
                    else:
                        inls_cur = _hl_inlines_for(arch, im.get("variant"), impl_needs)
                        inl_vpos = {
                            nm: {i for i, (_, _, mode) in enumerate(inl.params) if mode == "var"}
                            for nm, inl in inls_cur.items()
                        }
                        inf_b = _infer_fn_ret_below(
                            im["hl_lines"], im["first_line"], raw_params, fn_rec["clauses_text"],
                            callee_ret_below, inline_var_pos=inl_vpos, known_fns=fn_names,
                        )
                        if inf_b is not None:
                            callee_ret_below[fn_rec["name"]] = inf_b
                            callee_ret_below[fn_rec["symbol"]] = inf_b
                            fn_rec["clauses_text"] = _attach_returns_below(fn_rec["clauses_text"], inf_b)
                            fn_rec["_inferred_ret_below"] = inf_b
                    fn_rec["_ret_below_inferred"] = True
                if fn_rec.get("_inferred_ret_below") is not None and isinstance(im.get("hl_meta"), dict):
                    im["hl_meta"]["inferred_ret_below"] = fn_rec["_inferred_ret_below"]
                continue
            # `res` is the function with the declarations `moved` on the stack. The functions that call it are
            # lowered against what it will be, so the same is worked out, on a copy of its record; the record
            # itself gets the refusal, which gives the declarations, or says what stands against them.
            as_moved = dict(im, extra_clauses=list(im["extra_clauses"]), portable=True)
            account(as_moved, res)
            if "hl_meta" not in as_moved:
                not_lowered[arch].update((fn_rec["name"], fn_rec["symbol"]))
            if as_moved.get("stack_over") is not None:
                said = ode_hl.say_without_a_register(first, moved, over_stack=as_moved["stack_over"])
            elif as_moved.get("hl_err"):
                said = ode_hl.say_without_a_register(first, moved, then=ode_hl.HLErr(as_moved["hl_err"]))
            else:
                said = ode_hl.say_without_a_register(first, moved)
            im["hl_err"] = said + without
            if not im.get("portable"):
                raised.append(im)
    # Every function's refusal is said at once: each refused function of the source says its own first, and
    # then those of the others, in the order written.
    for a in TARGETS:
        refused = [(f["name"], f["impls"][a]) for f in fns
                   if (own is None or f["name"] in own) and f["impls"].get(a, {}).get("hl") and f["impls"][a].get("hl_err")]
        texts = [_demangle_pretty(im["hl_err"], pretty_names) for _, im in refused]
        for k, (_, im) in enumerate(refused):
            im["hl_err"] = texts[k] + "".join(
                f"\n\nalso, in fn `{name}`:\n{texts[j]}" for j, (name, _) in enumerate(refused) if j != k)
    if raised:
        raise UnifiedErr(_demangle_pretty(raised[0]["hl_err"], pretty_names))


def _refuse_mixed_body(lines, first_line, src):
    """Refuse a body that reads as instructions and has a statement of the high-level language, naming both."""
    mixed = ode_hl.mixed_body(lines)
    if mixed:
        (hi, hl), (ai, asm) = mixed
        raise UnifiedErr(
            f"{src}: line {first_line + hi}: `{hl}` is a statement of the high-level language, "
            f"and line {first_line + ai} (`{asm}`) is {ode_hl.asm_line(asm)}: {ode_hl.BOTH_KINDS}"
        )


def _parse_for_blocks(body_text, fn_name, body_start_line, src, force_hl=False):
    """Parse zero or more `for <arch>[:variant] ... { ... }` blocks OR a portable High-Level Ode body `{ ... }`."""
    pos = _skip_ws_and_comments(body_text, 0)
    n = len(body_text)
    if pos >= n:
        raise UnifiedErr(
            f"{src}: line {body_start_line}: `fn {fn_name}` has an empty body "
            f"(add statements or target `for x86_64` / `for arm64` blocks)"
        )
    if pos < n and not re.match(r"for\s+(?:x86_64|arm64)(?::[A-Za-z0-9_+.-]+)?\b", body_text[pos:]):
        dedented, start_line = _dedent_body(body_text, body_start_line)
        # (a body for both machines with no line that only a block of instructions holds is read as
        # high-level, so that what is wrong with it is said by the reading that could be right)
        if force_hl or ode_hl.is_hl_body(dedented) or not any(ode_hl.asm_line(ln.split("//", 1)[0].strip()) for ln in dedented):
            impls = {}
            for arch in TARGETS:
                impls[arch] = {
                    "arch": arch,
                    "variant": None,
                    "key": arch,
                    "extra_clauses": [],
                    "calling_text": None,
                    "lines": list(dedented),
                    "first_line": start_line,
                    "hl": True,
                    "portable": True,
                }
            return impls
        _refuse_mixed_body(dedented, start_line, src)
    impls = {}
    while pos < n:
        line_no = body_start_line + body_text.count("\n", 0, pos)
        m = re.match(r"for\s+([A-Za-z0-9_]+)(?::([A-Za-z0-9_+.-]+))?\b", body_text[pos:])
        if not m:
            snippet = body_text[pos:pos + 40].splitlines()[0]
            raise UnifiedErr(
                f"{src}: line {line_no}: inside `fn {fn_name}`, expected `for <arch> ... {{ ... }}`, got {snippet!r}"
            )
        arch = m.group(1)
        variant = m.group(2)
        if arch not in TARGETS:
            raise UnifiedErr(
                f"{src}: line {line_no}: `fn {fn_name}`: unsupported target `{arch}` (expected one of {', '.join(TARGETS)})"
            )
        key = f"{arch}:{variant}" if variant else arch
        if key in impls:
            raise UnifiedErr(f"{src}: line {line_no}: `fn {fn_name}` defines `for {key}` more than once")
        cur = _skip_ws_and_comments(body_text, pos + m.end())

        # Scan optional clauses before the implementation body `{`:
        # `asm`, `needs ...`, `stack ...`, `requires ...`, `calling { ... }`
        calling_text = None
        extra_clauses = []
        explicit_asm = False
        while cur < n:
            cur = _skip_ws_and_comments(body_text, cur)
            if cur >= n:
                raise UnifiedErr(f"{src}: line {line_no}: `for {key}` missing implementation body `{{ ... }}`")
            if body_text[cur] == "{":
                break
            am = re.match(r"asm\b", body_text[cur:])
            if am:
                if explicit_asm:
                    raise UnifiedErr(f"{src}: line {line_no}: `for {key}` says `asm` more than once")
                explicit_asm = True
                cur += am.end()
                continue
            cm = re.match(r"calling\b", body_text[cur:])
            if cm:
                if calling_text is not None:
                    raise UnifiedErr(f"{src}: line {line_no}: `for {key}` says `calling` more than once")
                bopen = _skip_ws_and_comments(body_text, cur + cm.end())
                if bopen >= n or body_text[bopen] != "{":
                    raise UnifiedErr(f"{src}: line {line_no}: `calling` must be followed by `{{ ... }}`")
                bclose = _find_matching_brace(body_text, bopen, src)
                calling_text = body_text[cur:bclose + 1]
                cur = bclose + 1
                continue
            km = re.match(r"(needs|stack|requires)\b", body_text[cur:])
            if km:
                # Consume clause up to next `asm`, `needs`, `stack`, `requires`, `calling`, or `{` at paren-depth 0.
                cstart = cur
                i = cur + km.end()
                pdepth = 0
                while i < n:
                    ch = body_text[i]
                    if ch == "/" and i + 1 < n and body_text[i + 1] == "/":
                        nl = body_text.find("\n", i)
                        i = n if nl == -1 else nl + 1
                        continue
                    if ch == "(":
                        pdepth += 1
                    elif ch == ")":
                        pdepth = max(0, pdepth - 1)
                    elif pdepth == 0:
                        if ch == "{":
                            break
                        if i > cstart and body_text[i - 1].isspace() and re.match(r"(?:asm|needs|stack|requires|calling)\b", body_text[i:]):
                            break
                    i += 1
                raw_cl = body_text[cstart:i].strip()
                if km.group(1) == "requires":
                    # Flatten line-wrapped `requires` clauses (stripping `//` comments) before comma splitting.
                    flat_cl = " ".join(
                        _strip_line_comment(ln).strip()
                        for ln in raw_cl.splitlines()
                        if _strip_line_comment(ln).strip()
                    )
                    for ln in _expand_comma_requires(flat_cl).splitlines():
                        ln_s = ln.strip()
                        if ln_s:
                            extra_clauses.append(ln_s)
                else:
                    extra_clauses.append(raw_cl)
                cur = i
                continue
            snippet = body_text[cur:cur + 35].splitlines()[0]
            raise UnifiedErr(
                f"{src}: line {line_no}: in `for {key}` header, expected `asm`, `needs`, `stack`, `requires`, `calling` or `{{`, got {snippet!r}"
            )

        bclose = _find_matching_brace(body_text, cur, src)
        asm_start_line = body_start_line + body_text.count("\n", 0, cur + 1)
        asm_body = body_text[cur + 1:bclose]
        # Strip leading/trailing empty lines while preserving exact source line numbers
        raw_lines = asm_body.split("\n")
        if raw_lines and not raw_lines[0].strip():
            raw_lines = raw_lines[1:]
            asm_start_line += 1
        if raw_lines and not raw_lines[-1].strip():
            raw_lines = raw_lines[:-1]
        # Dedent common leading whitespace so `place { ... }` / labels align cleanly for `odec.expand`
        non_empty = [ln for ln in raw_lines if ln.strip()]
        indent = min((len(ln) - len(ln.lstrip(" ")) for ln in non_empty), default=0)
        dedented = [ln[indent:] if len(ln) >= indent else ln.lstrip(" ") for ln in raw_lines]

        if explicit_asm:
            for li, raw_ln in enumerate(dedented):
                st_ln = raw_ln.split("//", 1)[0].strip()
                if re.match(r"^(?:let\s+|var\s+|stack(?:\s*\([^)]*\))?\s+(?:var|let)\s+|buf\s+|while\s+|join(?:\s|$)|return(?:\s|$))", st_ln):
                    raise UnifiedErr(
                        f"{src}: line {asm_start_line + li}: `for {key} asm` body contains High-Level Ode statement `{st_ln}`; "
                        f"remove `asm` for a High-Level Ode block or write raw {arch} instructions"
                    )
            is_hl = False
        else:
            is_hl = True if force_hl else ode_hl.is_hl_body(dedented)
        if not is_hl:
            _refuse_mixed_body(dedented, asm_start_line, src)
            # Guard raw assembly blocks against missing `ret` / empty bodies before reaching `kdecode`.
            asm_insns = []
            in_blk = False
            for raw_ln in dedented:
                s = re.sub(r"//.*|;.*|#.*", "", raw_ln).strip()
                if not s:
                    continue
                if in_blk:
                    if s == "}":
                        in_blk = False
                    continue
                if s.startswith(("place ", "place{", "check ", "check{")) and "{" in s:
                    if "}" not in s:
                        in_blk = True
                    continue
                if s.endswith(":") or s == "wrap":
                    continue
                asm_insns.append(s)
            if not asm_insns:
                raise UnifiedErr(
                    f"{src}: line {asm_start_line}: `{fn_name}` (`for {key}`) has an empty assembly body (missing `ret`?)"
                )
            last_ins = asm_insns[-1]
            if (
                "(" not in last_ins
                and last_ins != "ret"
                and not last_ins.startswith(("jmp ", "b "))
            ):
                raise UnifiedErr(
                    f"{src}: line {asm_start_line}: `{fn_name}` (`for {key}`) assembly body ends with `{last_ins}` "
                    f"instead of `ret` or a tail jump (code would run off the section)"
                )

        impls[key] = {
            "arch": arch,
            "variant": variant,
            "key": key,
            "extra_clauses": extra_clauses,
            "calling_text": calling_text,
            "lines": dedented,
            "first_line": asm_start_line,
            "hl": is_hl,
        }
        pos = _skip_ws_and_comments(body_text, bclose + 1)
    return impls


def _parse_single_unified(text, src="<ode>"):
    """Parse one unified `.ode` source file without resolving `use` links."""
    uses = []
    spec_defs = []
    data = []
    inlines = []
    hl_inlines = []
    fns = []
    fns_by_name = {}
    contract_errs = []
    declared_names = {}
    exports = {}

    def claim(kind_lbl, name, line_no, allow_multi_kind=None, symbol=None):
        if name in declared_names:
            prev_kind, prev_line = declared_names[name]
            if allow_multi_kind is None or prev_kind != allow_multi_kind:
                raise UnifiedErr(
                    f"{src}: line {line_no}: duplicate name `{name}` ({kind_lbl}); already declared as {prev_kind} on line {prev_line}"
                )
        else:
            declared_names[name] = (kind_lbl, line_no)
        if kind_lbl != "use":
            exports[name] = {"kind": kind_lbl, "symbol": symbol or name}

    pos = _skip_ws_and_comments(text, 0)
    n = len(text)
    while pos < n:
        line_no = text.count("\n", 0, pos) + 1
        rest = text[pos:]

        # 0. `use ALIAS = "<52-char-blake3-256>"` (content-addressed linked local namespace)
        m = re.match(r'^use\s+([A-Za-z_]\w*)\s*=\s*"([^"]+)"\s*(?://[^\n]*)?(?:\n|$)', rest)
        if m:
            alias, digest = m.group(1), m.group(2)
            if alias in ("frame", "budget", "reg", "place", "for", "if", "loop", "else", "let"):
                raise UnifiedErr(f"{src}: line {line_no}: `{alias}` cannot be used as a module alias")
            if not ode_canon.B32_RE.fullmatch(digest):
                hint = ""
                if os.path.isfile(src):
                    cand = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(src)), digest))
                    if os.path.isfile(cand):
                        hint = f'\n  use {alias} = "{module_hash_file(cand)}"  // BLAKE3-256 of {digest}'
                raise UnifiedErr(
                    f'{src}: line {line_no}: `use` takes a 52-char lowercase base-32 BLAKE3-256 module digest, '
                    f'not "{digest}" (run `ode hash <file.ode>`){hint}'
                )
            claim("use", alias, line_no)
            uses.append((alias, digest, line_no))
            pos = _skip_ws_and_comments(text, pos + m.end())
            continue
        if re.match(r"^use\b", rest):
            snippet = rest[:50].splitlines()[0]
            raise UnifiedErr(
                f'{src}: line {line_no}: expected `use ALIAS = "<52-char-blake3-256>"`, got {snippet!r}'
            )

        # 1. `def`, `sequence`, `layout` (brace-delimited spec blocks)
        m = re.match(r"^(def|sequence|layout)\s+([A-Za-z_]\w*)\b", rest)
        if m:
            claim(m.group(1), m.group(2), line_no)
            bopen = _find_open_brace(text, pos + m.end())
            if bopen == -1 or "=" in text[pos + m.end():bopen]:
                raise UnifiedErr(f"{src}: line {line_no}: `{m.group(1)} {m.group(2)}` body must be enclosed in `{{ ... }}`")
            bclose = _find_matching_brace(text, bopen, src)
            spec_defs.append((m.group(1), m.group(2), text[pos:bclose + 1], line_no))
            pos = _skip_ws_and_comments(text, bclose + 1)
            continue

        # 2. `const NAME = EXPR` (may span lines if brackets/parens are open)
        m = re.match(r"^const\s+([A-Za-z_]\w*)\s*=", rest)
        if m:
            claim("const", m.group(1), line_no)
            i = pos + m.end()
            depth = 0
            while i < n:
                ch = text[i]
                if ch == "/" and i + 1 < n and text[i + 1] == "/":
                    nl = text.find("\n", i)
                    if depth == 0:
                        i = n if nl == -1 else nl
                        break
                    i = n if nl == -1 else nl + 1
                    continue
                if ch in "([{":
                    depth += 1
                elif ch in ")]}":
                    depth = max(0, depth - 1)
                elif ch == "\n" and depth == 0:
                    break
                i += 1
            spec_defs.append(("const", m.group(1), text[pos:i].strip(), line_no))
            pos = _skip_ws_and_comments(text, i)
            continue

        # 3. `kind NAME: ...` or `lemma ...`
        m = re.match(r"^(kind|lemma)\s+([A-Za-z_]\w*)\b", rest)
        if m:
            nl = text.find("\n", pos)
            end = n if nl == -1 else nl
            if m.group(1) == "kind":
                claim("kind", m.group(2), line_no)
            spec_defs.append((m.group(1), m.group(2), _strip_line_comment(text[pos:end]).strip(), line_no))
            pos = _skip_ws_and_comments(text, end)
            continue

        # 4. `data [for ARCH] NAME = w0, w1, ...`
        m = re.match(r"^data\s+(?:for\s+(\w+)\s+)?([A-Za-z_]\w*)\s*=\s*([^\n]*)", rest)
        if m:
            darch = m.group(1)
            if darch is not None and darch not in TARGETS:
                raise UnifiedErr(f"{src}: line {line_no}: unsupported `data for {darch}`")
            claim("data", m.group(2), line_no, allow_multi_kind="data")
            words = [int(w.strip().replace("_", ""), 0) for w in _strip_line_comment(m.group(3)).split(",") if w.strip()]
            data.append((darch, m.group(2), words))
            pos = _skip_ws_and_comments(text, pos + m.end())
            continue

        # 5. `inline fn NAME [for ARCH] (params) [-> ty] [contract_clauses] ({ ... } | (for target[:variant] { ... })+)`
        m = re.match(r"^inline\s+fn\s+([A-Za-z_]\w*)(?:\s+for\s+(\w+))?\b", rest)
        if m:
            iname = m.group(1)
            iarch = m.group(2)
            if iarch is not None and iarch not in TARGETS:
                raise UnifiedErr(f"{src}: line {line_no}: unsupported `inline fn ... for {iarch}`")
            claim("inline", iname, line_no, allow_multi_kind="inline")
            after_inm = _skip_ws_and_comments(text, pos + m.end())
            if iarch is not None or after_inm >= n or text[after_inm] != "(":
                bopen = _find_open_brace(text, pos + m.end())
                if bopen == -1:
                    raise UnifiedErr(f"{src}: line {line_no}: `inline fn {iname}` missing `{{`")
                bclose = _find_matching_brace(text, bopen, src)
                raw_hdr = text[pos:bopen]
                if iarch is not None:
                    raw_hdr = re.sub(r"^(inline\s+fn\s+[A-Za-z_]\w*)\s+for\s+\w+", r"\1", raw_hdr, count=1)
                inlines.append((iarch, iname, raw_hdr + text[bopen:bclose + 1], line_no))
                pos = _skip_ws_and_comments(text, bclose + 1)
                continue

            pclose = _find_matching_paren(text, after_inm, src)
            raw_params_text = text[after_inm + 1:pclose].strip()
            # Scan header after `)` up to `{` or `for <arch>[:variant]`
            scan = pclose + 1
            bopen = -1
            direct_for_pos = -1
            s_pdepth = 0
            while scan < n:
                ch = text[scan]
                if ch == "/" and scan + 1 < n and text[scan + 1] == "/":
                    nl = text.find("\n", scan)
                    scan = n if nl == -1 else nl + 1
                    continue
                if ch == "(":
                    s_pdepth += 1
                elif ch == ")":
                    s_pdepth = max(0, s_pdepth - 1)
                elif s_pdepth == 0:
                    if ch == "{":
                        bopen = scan
                        break
                    if (scan == pclose + 1 or text[scan - 1].isspace()) and re.match(
                        r"for\s+(?:x86_64|arm64)(?::[A-Za-z0-9_+.-]+)?\b", text[scan:]
                    ):
                        direct_for_pos = scan
                        break
                scan += 1
            hdr_after_params = text[pclose + 1:(direct_for_pos if direct_for_pos != -1 else bopen)].strip() if (direct_for_pos != -1 or bopen != -1) else ""
            # Legacy raw-asm `inline fn` (has `distinct`/`changes` or non-HL asm body with no `for <target>` arms)
            is_legacy_asm = (
                direct_for_pos == -1
                and bopen != -1
                and (
                    bool(re.search(r"\b(?:distinct|changes)\b", hdr_after_params))
                    or not ode_hl.is_hl_inline(text[pos:_find_matching_brace(text, bopen, src) + 1])
                )
            )
            if is_legacy_asm:
                bclose = _find_matching_brace(text, bopen, src)
                inlines.append((None, iname, text[pos:bclose + 1], line_no))
                pos = _skip_ws_and_comments(text, bclose + 1)
                continue

            if direct_for_pos != -1:
                clauses_raw = text[pclose + 1:direct_for_pos].strip()
                cur_f = direct_for_pos
                end_f = direct_for_pos
                while cur_f < n:
                    cur_f = _skip_ws_and_comments(text, cur_f)
                    if cur_f >= n or not re.match(r"for\s+(?:x86_64|arm64)(?::[A-Za-z0-9_+.-]+)?\b", text[cur_f:]):
                        break
                    fm = re.match(r"for\s+(?:x86_64|arm64)(?::[A-Za-z0-9_+.-]+)?\b", text[cur_f:])
                    hpos = cur_f + fm.end()
                    while hpos < n:
                        hpos = _skip_ws_and_comments(text, hpos)
                        if hpos >= n:
                            raise UnifiedErr(f"{src}: line {line_no}: `inline fn {iname}` missing `{{` for target block")
                        if text[hpos] == "{":
                            break
                        hpos += 1
                    fclose = _find_matching_brace(text, hpos, src)
                    end_f = fclose + 1
                    cur_f = end_f
                body_start_line = text.count("\n", 0, direct_for_pos) + 1
                body_text = text[direct_for_pos:end_f]
                bclose = end_f - 1
            else:
                if bopen == -1:
                    raise UnifiedErr(f"{src}: line {line_no}: `inline fn {iname}` missing `{{`")
                clauses_raw = text[pclose + 1:bopen].strip()
                bclose = _find_matching_brace(text, bopen, src)
                body_start_line = text.count("\n", 0, bopen + 1) + 1
                body_text = text[bopen + 1:bclose]

            ret_ty = None
            m_rt = re.match(r"^->\s*([A-Za-z0-9_]+)\s*", clauses_raw)
            if m_rt:
                ret_ty = m_rt.group(1)
                if ret_ty not in ("u64", "u32", "u8", "u32x4", "u32x16", "number", "void"):
                    raise UnifiedErr(f"{src}: line {line_no}: `inline fn {iname}`: unsupported return type `{ret_ty}`")
                clauses_raw = clauses_raw[m_rt.end():].strip()
            # Normalize `u8` parameter bounds into `requires` (preserving `var`/`const` in `raw_params_text`)
            clean_p_for_norm = re.sub(r"\b(?:var|const)\s+", "", raw_params_text)
            params_text, u8_reqs = ode_hl.normalize_contract_params(clean_p_for_norm)
            clauses_text = _expand_comma_requires(clauses_raw)
            if u8_reqs:
                clauses_text = ("\n".join(u8_reqs) + ("\n" + clauses_text if clauses_text else "")).strip()
            impls = _parse_for_blocks(body_text, iname, body_start_line, src, force_hl=True)
            # Validate inline params eagerly so syntax errors surface with exact line numbers
            try:
                parsed_params = ode_hl.parse_hl_inline_params(iname, raw_params_text, line_no, src=src)
            except ode_hl.HLErr as exc:
                raise UnifiedErr(str(exc)) from exc
            has_contract = bool(re.search(r"(?m)^\s*(?:returns|ensures)\b", clauses_text))
            has_non_abi_param = any(
                mode in ("const", "var") or pty in ("u32x4", "u32x16")
                for _, pty, mode in parsed_params
            ) or ret_ty in ("u32x4", "u32x16")
            hl_inlines.append({
                "name": iname,
                "raw_params_text": raw_params_text,
                "params_text": params_text,
                "ret_ty": ret_ty,
                "clauses_text": clauses_text,
                "impls": impls,
                "line": line_no,
                "auditable": has_contract and not has_non_abi_param,
            })
            pos = _skip_ws_and_comments(text, bclose + 1)
            continue

        # 6. `fn NAME [as "SYM"] (args...) <contract clauses> { for <arch> ... }`
        m = re.match(r'^fn\s+([A-Za-z_]\w*)(?:\s+as\s+"([^"]+)")?', rest)
        if m:
            fname = m.group(1)
            fsym = m.group(2) or fname
            claim("fn", fname, line_no, symbol=fsym)
            after_name = _skip_ws_and_comments(text, pos + m.end())
            if after_name >= n or text[after_name] != "(":
                raise UnifiedErr(
                    f"{src}: line {line_no}: `fn {fname}` has no parameter list and contract; "
                    f"every Ode `fn` must declare parameters and a contract: `fn {fname}(...) requires/returns/ensures ... stack N {{ ... }}`"
                )
            pclose = _find_matching_paren(text, after_name, src)
            raw_params_text = text[after_name + 1:pclose].strip()
            params_text, u8_reqs = ode_hl.normalize_contract_params(raw_params_text)
            # Accept BOTH `fn f(...) <clauses> { ... }` AND direct `fn f(...) <clauses> for <arch> ... { ... }`
            # without redundant outer double braces.
            scan = pclose + 1
            bopen = -1
            direct_for_pos = -1
            s_pdepth = 0
            while scan < n:
                ch = text[scan]
                if ch == "/" and scan + 1 < n and text[scan + 1] == "/":
                    nl = text.find("\n", scan)
                    scan = n if nl == -1 else nl + 1
                    continue
                if ch == "(":
                    s_pdepth += 1
                elif ch == ")":
                    s_pdepth = max(0, s_pdepth - 1)
                elif s_pdepth == 0:
                    if ch == "{":
                        bopen = scan
                        break
                    if (scan == pclose + 1 or text[scan - 1].isspace()) and re.match(
                        r"for\s+(?:x86_64|arm64)(?::[A-Za-z0-9_+.-]+)?\b", text[scan:]
                    ):
                        direct_for_pos = scan
                        break
                scan += 1
            if direct_for_pos != -1:
                clauses_raw = text[pclose + 1:direct_for_pos].strip()
                # Consume one or more consecutive `for <arch>[:variant] [needs/stack/calling...] { ... }` blocks
                cur_f = direct_for_pos
                end_f = direct_for_pos
                while cur_f < n:
                    cur_f = _skip_ws_and_comments(text, cur_f)
                    if cur_f >= n or not re.match(r"for\s+(?:x86_64|arm64)(?::[A-Za-z0-9_+.-]+)?\b", text[cur_f:]):
                        break
                    # Skip optional `calling { ... }` blocks in the `for` header, then find the body `{ ... }`
                    fm = re.match(r"for\s+(?:x86_64|arm64)(?::[A-Za-z0-9_+.-]+)?\b", text[cur_f:])
                    hpos = cur_f + fm.end()
                    while hpos < n:
                        hpos = _skip_ws_and_comments(text, hpos)
                        if hpos >= n:
                            raise UnifiedErr(f"{src}: line {line_no}: `fn {fname}` missing `{{` for target block")
                        if text[hpos] == "{":
                            break
                        cm = re.match(r"calling\b", text[hpos:])
                        if cm:
                            copen = _skip_ws_and_comments(text, hpos + cm.end())
                            if copen >= n or text[copen] != "{":
                                raise UnifiedErr(f"{src}: line {line_no}: `calling` must be followed by `{{ ... }}`")
                            hpos = _find_matching_brace(text, copen, src) + 1
                            continue
                        hpos += 1
                    fclose = _find_matching_brace(text, hpos, src)
                    end_f = fclose + 1
                    cur_f = end_f
                body_start_line = text.count("\n", 0, direct_for_pos) + 1
                body_text = text[direct_for_pos:end_f]
                bclose = end_f - 1
            else:
                if bopen == -1:
                    raise UnifiedErr(f"{src}: line {line_no}: `fn {fname}` missing `{{`")
                clauses_raw = text[pclose + 1:bopen].strip()
                bclose = _find_matching_brace(text, bopen, src)
                body_start_line = text.count("\n", 0, bopen + 1) + 1
                body_text = text[bopen + 1:bclose]
            clauses_span_end = direct_for_pos if direct_for_pos != -1 else bopen
            clauses_span = text[pclose + 1:clauses_span_end]
            clauses_base_line = text.count("\n", 0, pclose + 1) + 1
            fn_ret_ty = None
            fn_cerr = None
            m_frt = re.match(
                r"^\s*->\s*([^\n{]+?)(?=\s*(?:\n|$|//|\b(?:requires|returns|ensures|writes|trace|stack|decreases|needs|preserves|clobbers|calling|for)\b))",
                clauses_span,
            )
            if m_frt:
                fn_ret_ty = m_frt.group(1).strip()
                if fn_ret_ty not in ("u64", "u32", "u8", "number", "void"):
                    fn_cerr = (
                        f"{src}: line {line_no}: `fn {fname}`: unsupported return type `{fn_ret_ty}` "
                        f"(expected u64, u32, u8, number, or void; to return multiple words, take a caller-provided output buffer parameter with `ensures out = ...`)"
                    )
                clauses_base_line += clauses_span[:m_frt.end()].count("\n")
                clauses_span = clauses_span[m_frt.end():]
                clauses_raw = clauses_span.strip()
            if fn_cerr is None:
                c_depth = 0
                prev_cont = False
                for cl_off, raw_cl in enumerate(clauses_span.splitlines()):
                    cs = _strip_line_comment(raw_cl).strip()
                    cl_ln = clauses_base_line + cl_off
                    if not cs:
                        continue
                    if c_depth == 0 and not prev_cont and not _CONTRACT_CLAUSE_RE.match(cs):
                        if not re.match(r"^(?:below|then|else|&&|\|\||[+\-*/%&|^,)\]}]|==|!=|<=|>=|<|>)", cs):
                            if re.fullmatch(r"\d+", cs):
                                fn_cerr = (
                                    f"{src}: line {cl_ln}: `fn {fname}`: unexpected bare integer `{cs}` "
                                    f"in contract header (did you mean `stack {cs}`?)"
                                )
                            else:
                                fn_cerr = (
                                    f"{src}: line {cl_ln}: `fn {fname}`: unknown contract clause `{cs}` "
                                    f"(expected `requires`, `ensures`, `returns`, `writes`, `trace`, `stack`, `needs`, or `decreases`)"
                                )
                            break
                    for ch in cs:
                        if ch in "([{":
                            c_depth += 1
                        elif ch in ")]}":
                            c_depth = max(0, c_depth - 1)
                    prev_cont = bool(
                        re.search(
                            r"(?:[(,[=+\-*/%&|^]|&&|\|\||==|!=|<=|>=|<|>|\b(?:then|else|in|on|of|below|requires|ensures|returns|writes|stack|needs|decreases))\s*$",
                            cs,
                        )
                    )
            clauses_text = _expand_comma_requires(clauses_raw)
            has_returns = bool(re.search(r"(?m)^\s*returns\b", clauses_text))
            if fn_cerr is None and fn_ret_ty in ("u8", "u32"):
                if not has_returns:
                    fn_cerr = (
                        f"{src}: line {line_no}: `fn {fname}` declares `-> {fn_ret_ty}` without a `returns` clause "
                        f"(add `returns <spec_expr>`)"
                    )
                else:
                    rb_lim = 256 if fn_ret_ty == "u8" else (1 << 32)
                    clauses_text = _attach_returns_below(clauses_text, rb_lim)
            parsed_fn_params = ode_hl.parse_param_list(raw_params_text)
            pnames_set = {nm for nm, _ in parsed_fn_params}
            if fn_cerr is None:
                for pname_i, pty_i in parsed_fn_params:
                    m_kw = re.match(r"^(writes|ensures|requires|returns|mut|in|inout)\s+([A-Za-z_][A-Za-z0-9_]*)$", pname_i.strip())
                    if m_kw:
                        kw_bad, real_nm = m_kw.group(1), m_kw.group(2)
                        fn_cerr = (
                            f"{src}: line {line_no}: `fn {fname}`: parameter `{pname_i}: {pty_i}` cannot start with `{kw_bad}` "
                            f"(only `stack` / `stack(arch)` is allowed before a parameter name; write `{real_nm}: {pty_i}` "
                            f"and declare output behavior in `ensures {real_nm} = ...` or `writes {real_nm}`)"
                        )
                        break
            if fn_cerr is None:
                try:
                    ode_hl.parse_param_storage(raw_params_text, src=f"{src}: line {line_no}")
                except ode_hl.HLErr as exc:
                    fn_cerr = str(exc)
            if fn_cerr is None:
                written_param_nms = set()
                for cl_l in clauses_text.splitlines():
                    cs_w = _strip_line_comment(cl_l).strip()
                    m_ew = re.match(r"^ensures\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*\[[^\]]*\])?\s*=(?!=)", cs_w)
                    if m_ew:
                        written_param_nms.add(m_ew.group(1))
                    m_sw = re.match(r"^writes\s+([A-Za-z_][A-Za-z0-9_]*)\b", cs_w)
                    if m_sw:
                        written_param_nms.add(m_sw.group(1))
                for pname_i, pty_i in parsed_fn_params:
                    m_blen = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\s+bytes$", pty_i.strip())
                    if m_blen and m_blen.group(1) not in pnames_set:
                        len_id = m_blen.group(1)
                        fn_cerr = (
                            f"{src}: line {line_no}: `fn {fname}`: buffer length `{len_id}` in `{pname_i}: {len_id} bytes` "
                            f"must also be declared as a numeric parameter (e.g. `{pname_i}: {len_id} bytes, {len_id}: number`)"
                        )
                        break
                    if m_blen and pname_i in written_param_nms:
                        len_id = m_blen.group(1)
                        fn_cerr = (
                            f"{src}: line {line_no}: `fn {fname}`: writable byte output `{pname_i}: {len_id} bytes` "
                            f"must have a fixed literal byte count (e.g. `{pname_i}: 512 bytes`), not a variable length `{len_id}`"
                        )
                        break
            if fn_cerr is None:
                buf_params_set = {
                    nm for nm, ty in parsed_fn_params
                    if re.search(r"\b(?:bytes|cvs|words)\b|\d+\s+u32\b", ty)
                }
                for cl_line in clauses_text.splitlines():
                    cs = _strip_line_comment(cl_line).strip()
                    m_dec = re.match(r"^decreases\s+(.+)$", cs)
                    if m_dec:
                        dec_expr = m_dec.group(1).strip()
                        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", dec_expr) or dec_expr not in pnames_set:
                            fn_cerr = (
                                f"{src}: line {line_no}: `fn {fname}`: `{cs}` on a `fn` contract must name a single "
                                f"numeric parameter (pass the remaining count as a parameter, e.g. `rem` with `decreases rem`, "
                                f"or rewrite the recursion as a `while` loop where `decreases {dec_expr}` is supported)"
                            )
                            break
                    m_req_eq = re.match(r"^requires\s+([A-Za-z_][A-Za-z0-9_]*)\s*=(?!=)\s*(.+)$", cs)
                    if m_req_eq:
                        lhs_nm = m_req_eq.group(1)
                        if lhs_nm in buf_params_set:
                            fn_cerr = (
                                f"{src}: line {line_no}: `fn {fname}`: `{cs}` cannot assert a buffer image in `requires` "
                                f"(`=` buffer-image clauses belong in `ensures`, not `requires` — pass the source inputs "
                                f"or fill `{lhs_nm}` via a helper with `ensures {lhs_nm} = ...`)"
                            )
                        else:
                            fn_cerr = (
                                f"{src}: line {line_no}: `fn {fname}`: `{cs}` uses single `=` in `requires`; "
                                f"use `==` for numeric equality in `requires` (`=` buffer-image clauses belong in `ensures`)"
                            )
                        break
                    m_req = re.match(r"^requires\s+(.+)$", cs)
                    if m_req:
                        req_body = m_req.group(1).strip()
                        # Skip `cvs` elementwise quantifier `requires buf[i] == ...`
                        if not re.match(r"^[A-Za-z_][A-Za-z0-9_]*\s*\[", req_body):
                            # Check each top-level call in `requires` (allow only aligned/disjoint)
                            bad_call = None
                            for mc in re.finditer(r"([A-Za-z_][A-Za-z0-9_.]*)\s*\(", req_body):
                                cn = mc.group(1)
                                if cn not in ("aligned", "disjoint"):
                                    bad_call = cn
                                    break
                            if bad_call is not None:
                                fn_cerr = (
                                    f"{src}: line {line_no}: `fn {fname}`: unsupported `requires` clause `{cs}` — "
                                    f"specification call `{bad_call}(...)` is not allowed in `requires` "
                                    f"(only linear numeric comparisons, `aligned(x, A)`, and `disjoint(a, b, G)` are supported; "
                                    f"make private helpers total over inputs)"
                                )
                                break
                            if "||" in req_body:
                                fn_cerr = (
                                    f"{src}: line {line_no}: `fn {fname}`: unsupported `requires` clause `{cs}` — "
                                    f"`||` disjunctions are not supported in `requires` "
                                    f"(only linear numeric comparisons, `aligned`, and `disjoint`)"
                                )
                                break
                            if "%" in req_body:
                                fn_cerr = (
                                    f"{src}: line {line_no}: `fn {fname}`: unsupported `requires` clause `{cs}` — "
                                    f"`%` is not linear in `requires` (use `aligned(x, A)` for power-of-two alignment)"
                                )
                                break
                    m_er = re.match(r"^ensures\s+(ret|result|r)\s*==\s*(.+)$", cs)
                    if m_er and not has_returns:
                        fn_cerr = (
                            f"{src}: line {line_no}: `fn {fname}`: write `returns {m_er.group(2).strip()}` "
                            f"instead of `{cs}` (`ensures` with `=` is for output buffers; `returns <expr>` specifies the return value)"
                        )
                        break
                    if re.match(r"^ensures\s+", cs):
                        rhs_part = re.sub(r"^ensures\s+", "", cs)
                        if not re.match(r"^[A-Za-z_][A-Za-z0-9_]*(?:\s*\[[^\]]*\])?\s*=(?!=)", rhs_part):
                            fn_cerr = (
                                f"{src}: line {line_no}: `fn {fname}`: unsupported boolean `ensures` clause `{cs}`; "
                                f"use `ensures <buf> = <expr>` (single `=`) for output buffers and `returns <expr>` "
                                f"(or `-> u32` / `-> u8` / `returns <expr> below N` for bounded scalar returns)"
                            )
                            break
            if u8_reqs:
                clauses_text = ("\n".join(u8_reqs) + ("\n" + clauses_text if clauses_text else "")).strip()
            impls = _parse_for_blocks(body_text, fname, body_start_line, src)

            if fn_cerr is None and not clauses_text and all(not im["extra_clauses"] for im in impls.values()):
                fn_cerr = (
                    f"{src}: line {line_no}: `fn {fname}` has no contract clauses; "
                    f"every Ode `fn` must state its contract (`returns ...` or `ensures ...`; `stack` is inferred unless explicit)"
                )
            if fn_cerr is not None:
                contract_errs.append((fname, fn_cerr))

            fn_rec = {
                "name": fname,
                "symbol": fsym,
                "params_text": params_text,
                "raw_params_text": raw_params_text,
                "ret_ty": fn_ret_ty,
                "clauses_text": clauses_text,
                "line": line_no,
                "impls": impls,
            }
            fns.append(fn_rec)
            fns_by_name[fname] = fn_rec
            pos = _skip_ws_and_comments(text, bclose + 1)
            continue

        # 7. Reject stray `contract` blocks in unified `.ode` (contracts belong on `fn`!)
        if re.match(r"^contract\b", rest):
            raise UnifiedErr(
                f"{src}: line {line_no}: standalone `contract` block inside `.ode`; "
                f"write contract clauses directly on `fn NAME(...) <clauses> {{ ... }}`"
            )

        m_use_fused = re.match(r"^use([A-Za-z_][A-Za-z0-9_]*)\s*=", rest)
        if m_use_fused:
            raise UnifiedErr(
                f"{src}: line {line_no}: missing space after `use` (write `use {m_use_fused.group(1)} = \"...\"`)"
            )

        snippet = rest[:40].splitlines()[0]
        raise UnifiedErr(f"{src}: line {line_no}: unexpected top-level item in `.ode`: {snippet!r}")

    if contract_errs:
        head = contract_errs[0][1]
        tail = "".join(f"\n\nalso, in fn `{nm}`:\n{msg}" for nm, msg in contract_errs[1:])
        raise UnifiedErr(head + tail)

    return {
        "uses": uses,
        "spec_defs": spec_defs,
        "data": data,
        "inlines": inlines,
        "hl_inlines": hl_inlines,
        "fns": fns,
        "fns_by_name": fns_by_name,
        "exports": exports,
    }


def _collect_param_names(params_text):
    """Extract parameter names from `a: bytes, n: number` or `a, at`."""
    names = set()
    if not params_text:
        return names
    # Split on top-level commas
    depth = 0
    cur = []
    for ch in params_text:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            part = "".join(cur).strip()
            m = re.match(r"^([A-Za-z_]\w*)\b", part)
            if m:
                names.add(m.group(1))
            cur = []
            continue
        cur.append(ch)
    part = "".join(cur).strip()
    m = re.match(r"^([A-Za-z_]\w*)\b", part)
    if m:
        names.add(m.group(1))
    return names


def _collect_local_binders(spec_text, initial=()):
    """Collect local binder names (`let x =`, `for i in`, `the least/greatest ... k`)."""
    binders = set(initial)
    for m in re.finditer(r"\b(?:let|for)\s+([A-Za-z_]\w*)\b", spec_text):
        binders.add(m.group(1))
    for m in re.finditer(r"\bthe\s+(?:least|greatest)\s+(?:number|power\s+of\s+two)\s+([A-Za-z_]\w*)\b", spec_text):
        binders.add(m.group(1))
    return binders


def _rewrite_spec_text(text, mod_prefix, mod_exports, uses_map, local_binders, src, base_line):
    """Token-aware rewriter for specification / contract / `place { ... }` text.

    - Rewrites `alias.member` (where `alias` is in `uses_map` and not shadowed by a local binder)
      to the target module's mangled identifier, refusing unknown members loudly.
    - Refuses bare `alias` (without `.member`) when not shadowed by a local binder.
    - For non-root modules (`mod_prefix != ""`), rewrites bare references to `mod_exports`
      (when not preceded by `.` and not in `local_binders`) to `mod_prefix + name`.
    """
    out = []
    i = 0
    n = len(text)
    prev_was_dot = False
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i)
            end = n if nl == -1 else nl + 1
            out.append(text[i:end])
            i = end
            prev_was_dot = False
            continue
        if ch == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if text[j] == '"':
                    j += 1
                    break
                j += 1
            out.append(text[i:j])
            i = j
            prev_was_dot = False
            continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] == "_"):
                j += 1
            ident = text[i:j]
            line_no = base_line + text.count("\n", 0, i)
            if not prev_was_dot and ident in uses_map and ident not in local_binders:
                if j < n and text[j] == "." and j + 1 < n and (text[j + 1].isalpha() or text[j + 1] == "_"):
                    k = j + 2
                    while k < n and (text[k].isalnum() or text[k] == "_"):
                        k += 1
                    member = text[j + 1:k]
                    dep = uses_map[ident]
                    if member not in dep["exports"]:
                        avail = _fmt_exports_hint(member, dep["exports"])
                        raise UnifiedErr(
                            f"{src}: line {line_no}: `{ident}.{member}` not found in `{dep['rel']}` (exports: {avail})"
                        )
                    exp = dep["exports"][member]
                    out.append(exp["target"] if (isinstance(exp, dict) and "target" in exp) else dep["prefix"] + member)
                    i = k
                    prev_was_dot = False
                    continue
                raise UnifiedErr(
                    f"{src}: line {line_no}: module alias `{ident}` must be qualified as `{ident}.<name>`"
                )
            # Do not mangle record-literal field keys (`{ field: ... }`) or typed param names (`x: bytes`).
            k_ws = j
            while k_ws < n and text[k_ws] in " \t":
                k_ws += 1
            followed_by_colon = k_ws < n and text[k_ws] == ":" and (k_ws + 1 >= n or text[k_ws + 1] != "=")
            if not prev_was_dot and not followed_by_colon and mod_prefix and ident in mod_exports and ident not in local_binders:
                out.append(mod_prefix + ident)
            else:
                out.append(ident)
            i = j
            prev_was_dot = False
            continue
        if ch == "." and i + 1 < n and text[i + 1] == ".":
            out.append("..")
            prev_was_dot = False
            i += 2
            continue
        out.append(ch)
        if ch == ".":
            prev_was_dot = True
        elif not ch.isspace():
            prev_was_dot = False
        i += 1
    return "".join(out)


def _rewrite_spec_decl(kind, name, raw_text, mod_prefix, mod_exports, uses_map, src, base_line):
    """Rewrite one top-level `const`/`def`/`sequence`/`layout`/`kind`/`lemma` declaration."""
    if kind in ("def", "sequence"):
        popen = raw_text.find("(")
        bopen = _find_open_brace(raw_text, 0)
        params = set()
        if popen != -1 and (bopen == -1 or popen < bopen):
            pclose = _find_matching_paren(raw_text, popen, src)
            params = _collect_param_names(raw_text[popen + 1:pclose])
            # For `sequence NAME(args) { h[0] = ... }`, also keep the sequence state name local.
            hdr = raw_text[:pclose + 1]
            body = raw_text[pclose + 1:]
            if mod_prefix:
                hdr = re.sub(
                    rf"^({kind}\s+){re.escape(name)}\b",
                    rf"\g<1>{mod_prefix}{name}",
                    hdr,
                    count=1,
                )
            binders = _collect_local_binders(body, params)
            if kind == "sequence":
                m_st = re.search(r"\{\s*([A-Za-z_]\w*)\s*\[", body)
                if m_st:
                    binders.add(m_st.group(1))
            return hdr + _rewrite_spec_text(body, mod_prefix, mod_exports, uses_map, binders, src, base_line)
    if kind == "layout":
        bopen = _find_open_brace(raw_text, 0)
        hdr = raw_text[:bopen + 1]
        body = raw_text[bopen + 1:]
        if mod_prefix:
            hdr = re.sub(rf"^(layout\s+){re.escape(name)}\b", rf"\g<1>{mod_prefix}{name}", hdr, count=1)
        # Inside layout `{ field: TYPE, ... }`, rewrite only type/size expressions after `:`.
        lines = body.split("\n")
        rewritten = []
        for idx, ln in enumerate(lines):
            if ":" in ln:
                left, right = ln.split(":", 1)
                right = _rewrite_spec_text(right, mod_prefix, mod_exports, uses_map, set(), src, base_line + idx)
                rewritten.append(left + ":" + right)
            else:
                rewritten.append(ln)
        return hdr + "\n".join(rewritten)
    if kind == "const":
        eq = raw_text.find("=")
        hdr = raw_text[:eq + 1]
        rhs = raw_text[eq + 1:]
        if mod_prefix:
            hdr = re.sub(rf"^(const\s+){re.escape(name)}\b", rf"\g<1>{mod_prefix}{name}", hdr, count=1)
        binders = _collect_local_binders(rhs)
        return hdr + _rewrite_spec_text(rhs, mod_prefix, mod_exports, uses_map, binders, src, base_line)
    # `kind` / `lemma`
    binders = _collect_local_binders(raw_text)
    return _rewrite_spec_text(raw_text, mod_prefix, mod_exports, uses_map, binders, src, base_line)


def _rewrite_asm_line(line, mod_prefix, mod_exports, uses_map, src, line_no):
    """Rewrite one non-place assembly / inline-body line for linked local namespaces."""
    # Split off trailing `// ...` comment so comments are untouched.
    code = _strip_line_comment(line)
    comment = line[len(code):]

    # 1. Replace every `alias.member` where `alias in uses_map`.
    def repl_qual(m):
        alias, member = m.group(1), m.group(2)
        if alias not in uses_map:
            return m.group(0)
        dep = uses_map[alias]
        if member not in dep["exports"]:
            avail = _fmt_exports_hint(member, dep["exports"])
            raise UnifiedErr(
                f"{src}: line {line_no}: `{alias}.{member}` not found in `{dep['rel']}` (exports: {avail})"
            )
        exp = dep["exports"][member]
        if "target" in exp:
            return exp["target"]
        if exp["kind"] == "fn":
            return dep["prefix"] + exp["symbol"]
        return dep["prefix"] + member

    code = re.sub(r"(?<!\.)\b([A-Za-z_]\w*)\.([A-Za-z_]\w*)\b", repl_qual, code)
    # Bare `call alias` / `bl alias` / `jmp alias` / `b alias` to compiled contracted libraries.
    m_lib_call = re.match(r"^(\s*(?:call|bl|jmp|b)\s+)([A-Za-z_]\w*)(\s*)$", code)
    if m_lib_call and m_lib_call.group(2) in uses_map and uses_map[m_lib_call.group(2)].get("is_compiled_lib"):
        code = m_lib_call.group(1) + uses_map[m_lib_call.group(2)]["entry_sym"] + m_lib_call.group(3)

    # 2. For non-root modules, mangle local `fn` call/tail-call targets, local `inline fn` calls,
    #    and local `data` symbol references without ever touching mnemonics or registers.
    if mod_prefix:
        # `call target` / `bl target` / `jmp target` / `b target`
        m = re.match(r"^(\s*(?:call|bl|jmp|b)\s+)([A-Za-z_]\w*)(\s*)$", code)
        if m and m.group(2) in mod_exports and mod_exports[m.group(2)]["kind"] == "fn":
            code = m.group(1) + mod_prefix + mod_exports[m.group(2)]["symbol"] + m.group(3)
        else:
            # Local `inline fn` call `NAME(...)`
            m_inl = re.match(r"^(\s*)([A-Za-z_]\w*)(\s*\(.*\)\s*)$", code)
            if m_inl and m_inl.group(2) in mod_exports and mod_exports[m_inl.group(2)]["kind"] == "inline":
                code = m_inl.group(1) + mod_prefix + m_inl.group(2) + m_inl.group(3)
            else:
                # Local `data` references in operand positions (after whitespace/punctuation, not mnemonic at start)
                local_data = {k for k, v in mod_exports.items() if v["kind"] == "data"}
                if local_data:
                    m_op = re.match(r"^(\s*[A-Za-z_][\w.]*\s+)(.*)$", code)
                    if m_op:
                        head, ops = m_op.group(1), m_op.group(2)
                        pat = r"(?<!\.)\b(" + "|".join(re.escape(k) for k in sorted(local_data, key=len, reverse=True)) + r")\b"
                        ops = re.sub(pat, lambda mm: mod_prefix + mm.group(1), ops)
                        code = head + ops
    return code + comment


def _rewrite_asm_lines(lines, first_line, fn_params, mod_prefix, mod_exports, uses_map, src):
    """Rewrite assembly lines of a `for <arch>` block, routing `place { ... }` through spec rewriting."""
    out = []
    reg_aliases = set()
    i = 0
    n = len(lines)
    while i < n:
        ln = lines[i]
        stripped = _strip_line_comment(ln).strip()
        if re.match(r"^reg\b", stripped):
            for part in stripped[3:].split(","):
                mm = re.fullmatch(r"\s*(\w+)\s*=\s*(\w+)\s*", part)
                if mm:
                    reg_aliases.add(mm.group(1))
        if re.match(r"^place\s*\{", stripped):
            # Gather multi-line `place { ... }` block
            block_lines = [ln]
            depth = stripped.count("{") - stripped.count("}")
            j = i + 1
            while depth > 0 and j < n:
                s2 = _strip_line_comment(lines[j])
                depth += s2.count("{") - s2.count("}")
                block_lines.append(lines[j])
                j += 1
            joined = "\n".join(block_lines)
            bopen = joined.find("{")
            hdr = joined[:bopen + 1]
            rest = joined[bopen + 1:]
            binders = _collect_local_binders(rest, fn_params) | reg_aliases
            rew = hdr + _rewrite_spec_text(rest, mod_prefix, mod_exports, uses_map, binders, src, first_line + i)
            out.extend(rew.split("\n"))
            i = j
            continue
        out.append(_rewrite_asm_line(ln, mod_prefix, mod_exports, uses_map, src, first_line + i))
        i += 1
    return out


_DECL_HDR_RE = re.compile(r"^\s*(const|def|sequence|layout|kind|lemma|machine)\s+([A-Za-z_]\w*)\b")


def _sub_code_lines(text, pat, repl):
    """Apply regex `pat` -> `repl` to code portions only, leaving `//` line comments untouched."""
    out = []
    for ln in text.split("\n"):
        code = _strip_line_comment(ln)
        out.append(pat.sub(repl, code) + ln[len(code):])
    return "\n".join(out)


def _unify_identical_spec_defs(
    merged_spec_defs, root_spec_names, merged_fns, merged_hl_inlines, merged_inlines, pretty_names
):
    """Unify alpha-equivalent imported `const`/`def` declarations across hash-pinned modules.

    Pure front-end canonicalization: root declarations are never dropped or renamed, non-identical
    declarations with the same name stay strictly isolated, and Bob's verifiers (`odeverify`,
    `verify2`) check every resulting function and proof independently.
    """
    if not merged_spec_defs:
        return merged_spec_defs
    try:
        consts, fns, _machines = ode.Parser("\n\n".join(merged_spec_defs) + "\n").file()
    except Exception:
        return merged_spec_defs

    intern_tbl = {}
    canon_const_id = {}
    canon_def_id = {}
    active = set()

    def _ik(t):
        cid = intern_tbl.get(t)
        if cid is None:
            cid = len(intern_tbl)
            intern_tbl[t] = cid
        return cid

    def _norm_expr(e, env, own, saw_cycle, next_bid):
        tag = e[0]
        if tag == "num":
            return ("num", e[1])
        if tag == "name":
            x = e[1]
            if x in env:
                return ("bvar", env[x])
            if x in consts:
                if x in active:
                    saw_cycle[0] = True
                    return ("cycle_const", x)
                return ("const_ref", _canon_const(x))
            return ("free", x)
        if tag == "bin":
            return ("bin", e[1], _norm_expr(e[2], env, own, saw_cycle, next_bid), _norm_expr(e[3], env, own, saw_cycle, next_bid))
        if tag == "not":
            return ("not", _norm_expr(e[1], env, own, saw_cycle, next_bid))
        if tag == "ifx":
            return ("ifx", _norm_expr(e[1], env, own, saw_cycle, next_bid), _norm_expr(e[2], env, own, saw_cycle, next_bid), _norm_expr(e[3], env, own, saw_cycle, next_bid))
        if tag == "index":
            return ("index", _norm_expr(e[1], env, own, saw_cycle, next_bid), _norm_expr(e[2], env, own, saw_cycle, next_bid))
        if tag == "slice":
            return ("slice", _norm_expr(e[1], env, own, saw_cycle, next_bid), _norm_expr(e[2], env, own, saw_cycle, next_bid), _norm_expr(e[3], env, own, saw_cycle, next_bid))
        if tag == "field":
            return ("field", _norm_expr(e[1], env, own, saw_cycle, next_bid), e[2])
        if tag == "with":
            return ("with", _norm_expr(e[1], env, own, saw_cycle, next_bid), tuple((_norm_expr(k, env, own, saw_cycle, next_bid), _norm_expr(v, env, own, saw_cycle, next_bid)) for k, v in e[2]))
        if tag == "list":
            return ("list", tuple(_norm_expr(a, env, own, saw_cycle, next_bid) for a in e[1]))
        if tag == "record":
            return ("record", tuple((fn, _norm_expr(v, env, own, saw_cycle, next_bid)) for fn, v in e[1]))
        if tag == "each":
            body_e, var, lo_e, hi_e = e[1], e[2], e[3], e[4]
            inner = dict(env)
            bid = next_bid[0]
            next_bid[0] += 1
            inner[var] = ("B", bid)
            return ("each", _norm_expr(body_e, inner, own, saw_cycle, next_bid), _norm_expr(lo_e, env, own, saw_cycle, next_bid), _norm_expr(hi_e, env, own, saw_cycle, next_bid))
        if tag == "the":
            which, var, among, cond = e[1], e[2], e[3], e[4]
            inner = dict(env)
            bid = next_bid[0]
            next_bid[0] += 1
            inner[var] = ("B", bid)
            na = ("range", _norm_expr(among[1], env, own, saw_cycle, next_bid), _norm_expr(among[2], env, own, saw_cycle, next_bid)) if among[0] == "range" else ("powers",)
            return ("the", which, na, _norm_expr(cond, inner, own, saw_cycle, next_bid))
        if tag == "call":
            fn, args = e[1], e[2]
            nargs = tuple(_norm_expr(a, env, own, saw_cycle, next_bid) for a in args)
            if fn == own:
                return ("call_self", nargs)
            if fn in fns:
                if fn in active:
                    saw_cycle[0] = True
                    return ("cycle_def", fn, nargs)
                return ("call_def", _canon_def(fn), nargs)
            return ("call_ext", fn, nargs)
        return ("other", repr(e))

    def _canon_const(name):
        if name in canon_const_id:
            return canon_const_id[name]
        active.add(name)
        saw_cycle = [False]
        try:
            ne = _norm_expr(consts[name], {}, None, saw_cycle, [0])
        finally:
            active.discard(name)
        cid = _ik(("opaque_const", name) if saw_cycle[0] else ("const", ne))
        canon_const_id[name] = cid
        return cid

    def _canon_def(name):
        if name in canon_def_id:
            return canon_def_id[name]
        params, body = fns[name]
        if any(st[0] not in ("set", "expr") for st in body):
            cid = _ik(("opaque_def", name))
            canon_def_id[name] = cid
            return cid
        active.add(name)
        saw_cycle = [False]
        next_bid = [len(params)]
        env = {p: ("P", i) for i, p in enumerate(params)}
        nbody = []
        try:
            for st in body:
                if st[0] == "set":
                    ne = _norm_expr(st[2], env, name, saw_cycle, next_bid)
                    nbody.append(("set", ne))
                    env = dict(env)
                    bid = next_bid[0]
                    next_bid[0] += 1
                    env[st[1]] = ("L", bid)
                else:
                    nbody.append(("expr", _norm_expr(st[1], env, name, saw_cycle, next_bid)))
        finally:
            active.discard(name)
        cid = _ik(("opaque_def", name) if saw_cycle[0] else ("def", len(params), tuple(nbody)))
        canon_def_id[name] = cid
        return cid

    try:
        for cname in consts:
            _canon_const(cname)
        for fname in fns:
            _canon_def(fname)
    except RecursionError:
        return merged_spec_defs

    # Collect all local binder names so rewriting an imported symbol to a root name can never be captured.
    all_binders = set()

    def _collect_expr_binders(e):
        if not isinstance(e, tuple) or not e:
            return
        tag = e[0]
        if tag == "each":
            all_binders.add(e[2])
            _collect_expr_binders(e[1]); _collect_expr_binders(e[3]); _collect_expr_binders(e[4])
        elif tag == "the":
            all_binders.add(e[2])
            if e[3][0] == "range":
                _collect_expr_binders(e[3][1]); _collect_expr_binders(e[3][2])
            _collect_expr_binders(e[4])
        elif tag in ("bin", "index"):
            _collect_expr_binders(e[2]); _collect_expr_binders(e[3]) if tag == "bin" else _collect_expr_binders(e[1])
        elif tag in ("ifx", "slice"):
            _collect_expr_binders(e[1]); _collect_expr_binders(e[2]); _collect_expr_binders(e[3])
        elif tag in ("not", "field"):
            _collect_expr_binders(e[1])
        elif tag == "list":
            for a in e[1]: _collect_expr_binders(a)
        elif tag == "call":
            for a in e[2]: _collect_expr_binders(a)
        elif tag == "record":
            for _fn, v in e[1]: _collect_expr_binders(v)
        elif tag == "with":
            _collect_expr_binders(e[1])
            for k, v in e[2]: _collect_expr_binders(k); _collect_expr_binders(v)

    for _fn, (ps, body) in fns.items():
        all_binders.update(ps)
        for st in body:
            if st[0] == "set":
                all_binders.add(st[1])
                _collect_expr_binders(st[2])
            elif st[0] == "expr":
                _collect_expr_binders(st[1])
    for fn_rec in merged_fns:
        all_binders.update(_collect_param_names(fn_rec["params_text"]))
        all_binders.update(_collect_local_binders(fn_rec["clauses_text"]))
    for inl_rec in merged_hl_inlines:
        all_binders.update(_collect_param_names(inl_rec["params_text"]))
        all_binders.update(_collect_local_binders(inl_rec["clauses_text"]))

    # Group declarations by (kind, canon_id); prefer root names, never drop or rename root decls.
    parsed_blocks = []
    groups = {}
    for raw in merged_spec_defs:
        m = _DECL_HDR_RE.match(raw)
        kind, name = (m.group(1), m.group(2)) if m else (None, None)
        parsed_blocks.append((kind, name, raw))
        cid = canon_const_id.get(name) if kind == "const" else (canon_def_id.get(name) if kind == "def" else None)
        if cid is not None:
            groups.setdefault((kind, cid), []).append(name)

    alias_map = {}
    for (_kind, _cid), names in groups.items():
        if len(names) < 2:
            continue
        roots = [nm for nm in names if nm in root_spec_names]
        non_roots = [nm for nm in names if nm not in root_spec_names]
        # Only alias into a root name when it cannot be captured by any local binder.
        safe_roots = [nm for nm in roots if nm not in all_binders]
        if safe_roots:
            safe_root_set = set(safe_roots)
            for nm in non_roots:
                base = re.sub(r"^[mb]\d+__", "", nm)
                alias_map[nm] = base if base in safe_root_set else safe_roots[0]
        elif len(non_roots) >= 2:
            rep = non_roots[0]
            for nm in non_roots[1:]:
                alias_map[nm] = rep

    if not alias_map:
        return merged_spec_defs
    assert all(re.match(r"^[mb]\d+__", k) for k in alias_map), f"non-imported alias key: {alias_map}"

    # Allow `0..m1__N` range bounds while still skipping member access `.m1__N`.
    pat = re.compile(
        r"(?<![A-Za-z0-9_])(?<!(?<!\.)\.)("
        + "|".join(re.escape(k) for k in sorted(alias_map, key=len, reverse=True))
        + r")(?![A-Za-z0-9_])"
    )
    repl = lambda m: alias_map[m.group(1)]

    # Drop aliased decls, rewrite references, and topologically order `const` blocks.
    kept_consts = {}
    const_order = []
    kept_other = []
    for kind, name, raw in parsed_blocks:
        if kind in ("const", "def") and name in alias_map:
            continue
        rew = _sub_code_lines(raw, pat, repl)
        if kind == "const" and name:
            kept_consts[name] = rew
            const_order.append(name)
        else:
            kept_other.append(rew)

    sorted_consts = []
    if const_order:
        const_set = set(const_order)
        vis = set()

        def _visit_const(cn):
            if cn in vis:
                return
            vis.add(cn)
            code_lines = "\n".join(_strip_line_comment(l) for l in kept_consts[cn].split("\n"))
            rhs = code_lines.split("=", 1)[1] if "=" in code_lines else ""
            for dep in re.findall(r"\b[A-Za-z_]\w*\b", rhs):
                if dep != cn and dep in const_set:
                    _visit_const(dep)
            sorted_consts.append(kept_consts[cn])

        for cn in const_order:
            _visit_const(cn)

    import ode_lib
    const_alias_set = {k for k in alias_map if k in consts}
    for fn_rec in merged_fns:
        fn_rec["params_text"] = _sub_code_lines(fn_rec["params_text"], pat, repl)
        fn_rec["clauses_text"] = _sub_code_lines(fn_rec["clauses_text"], pat, repl)
        for im in fn_rec["impls"].values():
            im["extra_clauses"] = [_sub_code_lines(ec, pat, repl) for ec in im["extra_clauses"]]
            im["lines"] = [_sub_code_lines(ln, pat, repl) for ln in im["lines"]]
        lib = fn_rec.get("compiled_lib")
        if lib is not None:
            lib_copy = dict(lib)
            lib_copy["entry_params_text"] = _sub_code_lines(lib["entry_params_text"], pat, repl)
            lib_copy["entry_clauses_text"] = _sub_code_lines(lib["entry_clauses_text"], pat, repl)
            lib_copy["helper_contracts"] = [(s, _sub_code_lines(c, pat, repl)) for s, c in lib["helper_contracts"]]
            lib_copy["const_names"] = {alias_map.get(c, c) for c in lib["const_names"]}
            lib_copy["prebuilt_proofs"] = {
                s: ode_lib.remap_proof_lines_for_top(lines, alias_map, const_names=const_alias_set)
                for s, lines in lib["prebuilt_proofs"].items()
            }
            fn_rec["compiled_lib"] = lib_copy

    for inl_rec in merged_hl_inlines:
        inl_rec["params_text"] = _sub_code_lines(inl_rec["params_text"], pat, repl)
        inl_rec["clauses_text"] = _sub_code_lines(inl_rec["clauses_text"], pat, repl)
        for im in inl_rec["impls"].values():
            im["extra_clauses"] = [_sub_code_lines(ec, pat, repl) for ec in im["extra_clauses"]]
            im["lines"] = [_sub_code_lines(ln, pat, repl) for ln in im["lines"]]

    for idx_i, (iarch, raw_inl, ilno) in enumerate(merged_inlines):
        merged_inlines[idx_i] = (iarch, _sub_code_lines(raw_inl, pat, repl), ilno)

    for k in alias_map:
        pretty_names.pop(k, None)

    return sorted_consts + kept_other


def parse_unified(text, src="<ode>", resolve_uses=True, c_abi_fn=None, stores=(), target=None, verifier="odeverify"):
    """Parse a unified `.ode` source file (closed local namespace) and resolve content-addressed `use` links.

    Returns a dict:
      - `spec_defs`: list of raw top-level `const`/`def`/`sequence`/`layout`/`kind`/`lemma` blocks
      - `data`: list of `(arch_or_None, name, [words])`
      - `inlines`: list of `(arch_or_None, raw_inline_text, start_line)`
      - `hl_inlines`: list of structured High-Level `inline fn` records
      - `fns`: list of function dicts in topological source order (dependencies before root):
          {name, symbol, params_text, clauses_text, line, impls: {key: impl_dict}}
      - `fns_by_name`: {name: fn_dict}
      - `root_fns`: list of function dicts declared directly in the root file
      - `pretty_names`: {mangled_name: "alias.name"} for human-readable glossaries
    """
    import ode_lib
    import ode2_parse
    import ode2_lower
    ode2_meta = None
    if ode2_parse.is_ode2_source(text):
        text, ode2_meta = ode2_lower.compile_ode2_to_lowered_source(text, src=src)
    root_parsed = _parse_single_unified(text, src)
    if ode2_meta:
        pa_fns = ode2_meta.get("preserves_all_fns") or set()
        for f in root_parsed["fns"]:
            if f["name"] in pa_fns:
                f["preserves_all"] = True
    if not resolve_uses or not root_parsed["uses"]:
        all_inlines = [(arch, raw, lno) for arch, _, raw, lno in root_parsed["inlines"]]
        all_hl_inlines = list(root_parsed["hl_inlines"])
        root_spec_raw = [raw for _, _, raw, _ in root_parsed["spec_defs"]]
        _lower_all_hl(
            root_parsed["fns"], root_parsed["data"], src,
            c_abi_fn=c_abi_fn, inlines=all_inlines, hl_inlines=all_hl_inlines,
            file_consts=_extract_scalar_consts(root_spec_raw),
            spec_def_names=_extract_spec_def_names(root_spec_raw),
        )
        return {
            "spec_defs": root_spec_raw,
            "data": root_parsed["data"],
            "inlines": [(arch, raw, lno) for arch, raw, lno in all_inlines if not ode_hl.is_hl_inline(raw)],
            "hl_inlines": all_hl_inlines,
            "fns": root_parsed["fns"],
            "fns_by_name": root_parsed["fns_by_name"],
            "root_fns": list(root_parsed["fns"]),
            "pretty_names": {},
        }

    store_dirs = ode_lib.default_stores(stores)
    want_target = ode_lib.norm_target(target)
    if want_target is None:
        # Infer target if root implements a single explicit arch, else host arch.
        arches = sorted({im["arch"] for f in root_parsed["fns"] for im in f["impls"].values() if not im.get("portable")})
        if len(arches) == 1:
            want_target = arches[0]
        else:
            import platform as _plat
            m = _plat.machine().lower()
            want_target = "arm64" if m in ("arm64", "aarch64") else "x86_64"
    dir_index_cache = {}  # abs_dir -> {digest: (full_path, raw_bytes)}
    compiled_lib_counter = [0]

    def _index_dir(d):
        if d in dir_index_cache:
            return dir_index_cache[d]
        idx = {}
        if os.path.isdir(d):
            for entry in sorted(os.listdir(d)):
                if not entry.endswith(".ode"):
                    continue
                fp = os.path.join(d, entry)
                try:
                    st = os.stat(fp)
                except OSError:
                    continue
                if not stat.S_ISREG(st.st_mode):
                    continue
                ckey = (fp, st.st_mtime_ns, st.st_size)
                cached = _FILE_DIGEST_CACHE.get(ckey)
                if cached is not None:
                    h, raw_b = cached
                else:
                    with open(fp, "rb") as f:
                        raw_b = f.read()
                    h = ode_canon.blake3_b32(raw_b)
                    if len(_FILE_DIGEST_CACHE) >= 4096:
                        _FILE_DIGEST_CACHE.clear()
                    _FILE_DIGEST_CACHE[ckey] = (h, raw_b)
                if h not in idx:
                    idx[h] = (fp, raw_b)
        dir_index_cache[d] = idx
        return idx

    def _resolve_digest(digest, cur_path, alias, lno):
        search_dirs = []
        if cur_path and os.path.isfile(cur_path):
            d0 = os.path.dirname(os.path.abspath(cur_path))
            search_dirs.append(d0)
        for sd in store_dirs:
            if sd not in search_dirs:
                search_dirs.append(sd)
        # 1. Fast O(1) lookup for `<dir>/<digest>.ode` with strict BLAKE3-256 verification.
        for d in search_dirs:
            cand = os.path.join(d, f"{digest}.ode")
            if os.path.isfile(cand):
                with open(cand, "rb") as f:
                    raw_b = f.read()
                got = ode_canon.blake3_b32(raw_b)
                if got != digest:
                    raise UnifiedErr(
                        f"{cur_path}: line {lno}: integrity mismatch for `{cand}`: "
                        f"BLAKE3-256 is `{got}`, expected `{digest}`"
                    )
                return ("source", cand, raw_b.decode("utf-8"))
        # 2. Content-indexed lookup across `*.ode` files in each searched directory.
        avail = []
        for d in search_dirs:
            idx = _index_dir(d)
            if digest in idx:
                fp, raw_b = idx[digest]
                return ("source", fp, raw_b.decode("utf-8"))
            for h, (fp, _) in sorted(idx.items(), key=lambda kv: os.path.basename(kv[1][0])):
                avail.append(f"{os.path.basename(fp)} = {h}")
        # 3. Hash-pinned compiled contracted library lookup (`<C52>.o` + `.proof` for `want_target`).
        if ode_lib.find_compiled_lib(digest, search_dirs, want_target) is not None:
            return ("compiled_lib", search_dirs, digest)
        dirs_s = ", ".join(search_dirs) if search_dirs else "(none)"
        avail_s = ""
        if avail:
            shown = avail[:10]
            more = f" (+{len(avail) - 10} more)" if len(avail) > 10 else ""
            avail_s = "\n  available modules: " + ", ".join(shown) + more
        raise UnifiedErr(
            f'{cur_path}: line {lno}: `use {alias} = "{digest}"`: module or contracted library digest not found '
            f'for target `{want_target}` in [{dirs_s}]; pass `--store DIR` or place the `.ode` or `.o`/`.proof` '
            f'beside the importing file{avail_s}'
        )

    ROOT_KEY = "__root__"
    mods = {}      # digest (or ROOT_KEY) -> module record
    order = []     # keys in post-order (dependencies before dependents, root last)
    visiting = []  # stack of keys for cycle detection

    def load_mod(key, path, raw_text=None):
        if key in visiting:
            cyc = " -> ".join(visiting[visiting.index(key):] + [key])
            raise UnifiedErr(f"{path}: circular `use` dependency: {cyc}")
        if key in mods:
            return mods[key]
        visiting.append(key)
        mod_ode2_meta = None
        if raw_text is not None and ode2_parse.is_ode2_source(raw_text):
            raw_text, mod_ode2_meta = ode2_lower.compile_ode2_to_lowered_source(raw_text, src=path)
        parsed = _parse_single_unified(raw_text, path)
        if mod_ode2_meta:
            pa_fns = mod_ode2_meta.get("preserves_all_fns") or set()
            for f in parsed["fns"]:
                if f["name"] in pa_fns:
                    f["preserves_all"] = True
        dep_map = {}
        for alias, digest, lno in parsed["uses"]:
            resolved = _resolve_digest(digest, path, alias, lno)
            if resolved[0] == "compiled_lib":
                _, sdirs, lib_digest = resolved
                lib_key = f"__lib__{lib_digest}"
                if lib_key in mods:
                    dep_map[alias] = mods[lib_key]
                else:
                    compiled_lib_counter[0] += 1
                    pref = f"b{compiled_lib_counter[0]}__"
                    try:
                        lib = ode_lib.load_compiled_lib(
                            lib_digest, sdirs, want_target, pref, verifier=verifier,
                        )
                    except ValueError as exc:
                        raise UnifiedErr(f"{path}: line {lno}: {exc}") from exc
                    if lib is None:
                        raise UnifiedErr(
                            f"{path}: line {lno}: imported contracted library `{lib_digest}` "
                            f"for target `{want_target}` disappeared before load"
                        )
                    lib_exports = {k: {"kind": "def", "target": v} for k, v in lib["exports"].items()}
                    lrec = {
                        "path": lib["obj_path"],
                        "key": lib_key,
                        "rel": os.path.basename(lib["obj_path"]),
                        "is_compiled_lib": True,
                        "compiled_lib": lib,
                        "entry_sym": lib["entry_sym"],
                        "exports": lib_exports,
                        "dep_map": {},
                        "prefix": pref,
                    }
                    mods[lib_key] = lrec
                    order.append(lib_key)
                    dep_map[alias] = lrec
            else:
                _, dep_path, dep_text = resolved
                dep_mod = load_mod(digest, dep_path, raw_text=dep_text)
                dep_map[alias] = dep_mod
        visiting.pop()
        rec = {
            "path": path,
            "key": key,
            "rel": os.path.basename(path) if path else key,
            "parsed": parsed,
            "exports": parsed["exports"],
            "dep_map": dep_map,
            "prefix": "",
        }
        mods[key] = rec
        order.append(key)
        return rec

    load_mod(ROOT_KEY, src, raw_text=text)

    # Assign deterministic prefixes: imported source modules get `m1__`, `m2__`, ...; root gets `""`.
    idx = 1
    for mkey in order:
        if mkey != ROOT_KEY and not mods[mkey].get("is_compiled_lib"):
            mods[mkey]["prefix"] = f"m{idx}__"
            idx += 1

    # Record readable glossary names (`m1__foo` -> `alias.foo`, `b1__entry` -> `alias`) for root's direct uses.
    pretty_names = {}
    root_mod = mods[ROOT_KEY]
    for alias, dep in root_mod["dep_map"].items():
        if dep.get("is_compiled_lib"):
            pretty_names[dep["entry_sym"]] = alias
            for exp_name, exp_info in dep["exports"].items():
                pretty_names[exp_info["target"]] = f"{alias}.{exp_name}"
        else:
            for exp_name in dep["exports"]:
                pretty_names[dep["prefix"] + exp_name] = f"{alias}.{exp_name}"

    merged_spec_defs = []
    merged_data = []
    merged_inlines = []
    merged_hl_inlines = []
    merged_fns = []
    merged_fns_by_name = {}
    root_fns = []

    for mkey in order:
        mod = mods[mkey]
        if mod.get("is_compiled_lib"):
            lib = mod["compiled_lib"]
            merged_spec_defs.extend(lib["spec_defs"])
            lib_fn = {
                "name": lib["entry_sym"],
                "symbol": lib["entry_sym"],
                "params_text": lib["entry_params_text"],
                "raw_params_text": lib["entry_params_text"],
                "clauses_text": lib["entry_clauses_text"],
                "line": 1,
                "impls": {},
                "compiled_lib": lib,
            }
            merged_fns.append(lib_fn)
            merged_fns_by_name[lib["entry_sym"]] = lib_fn
            continue
        p = mod["parsed"]
        pref = mod["prefix"]
        exps = mod["exports"]
        umap = mod["dep_map"]
        msrc = mod["path"]

        for kind, name, raw_blk, lno in p["spec_defs"]:
            merged_spec_defs.append(
                _rewrite_spec_decl(kind, name, raw_blk, pref, exps, umap, msrc, lno)
            )

        for darch, dname, words in p["data"]:
            merged_data.append((darch, pref + dname, words))

        for iarch, iname, raw_inl, lno in p["inlines"]:
            ilines = raw_inl.split("\n")
            if pref:
                ilines[0] = re.sub(
                    rf"^(inline\s+fn\s+){re.escape(iname)}\b",
                    rf"\g<1>{pref}{iname}",
                    ilines[0],
                    count=1,
                )
            if ode_hl.is_hl_inline(raw_inl):
                rew_body = [ilines[0]] + _rewrite_hl_lines(ilines[1:], lno + 1, pref, exps, umap, msrc)
            else:
                rew_body = [ilines[0]] + [
                    _rewrite_asm_line(ln, pref, exps, umap, msrc, lno + k)
                    for k, ln in enumerate(ilines[1:], start=1)
                ]
            merged_inlines.append((iarch, "\n".join(rew_body), lno))

        for inl_rec in p["hl_inlines"]:
            inl_params = _collect_param_names(inl_rec["params_text"])
            new_iname = pref + inl_rec["name"]
            rew_params = _rewrite_spec_text(inl_rec["params_text"], pref, exps, umap, inl_params, msrc, inl_rec["line"])
            cl_binders = _collect_local_binders(inl_rec["clauses_text"], inl_params)
            rew_clauses = _rewrite_spec_text(inl_rec["clauses_text"], pref, exps, umap, cl_binders, msrc, inl_rec["line"])
            new_impls = {}
            for k, im in inl_rec["impls"].items():
                rew_extra = [
                    _rewrite_spec_text(ec, pref, exps, umap, _collect_local_binders(ec, inl_params), msrc, im["first_line"])
                    for ec in im["extra_clauses"]
                ]
                rew_lines = _rewrite_hl_lines(im["lines"], im["first_line"], pref, exps, umap, msrc)
                new_impls[k] = dict(im, extra_clauses=rew_extra, lines=rew_lines)
            merged_hl_inlines.append({
                "name": new_iname,
                "raw_params_text": inl_rec["raw_params_text"],
                "params_text": rew_params,
                "ret_ty": inl_rec["ret_ty"],
                "clauses_text": rew_clauses,
                "impls": new_impls,
                "line": inl_rec["line"],
                "auditable": inl_rec["auditable"],
            })

        for fn_rec in p["fns"]:
            fn_params = _collect_param_names(fn_rec["params_text"])
            new_name = pref + fn_rec["name"]
            new_sym = pref + fn_rec["symbol"]
            rew_params = _rewrite_spec_text(fn_rec["params_text"], pref, exps, umap, fn_params, msrc, fn_rec["line"])
            cl_binders = _collect_local_binders(fn_rec["clauses_text"], fn_params)
            rew_clauses = _rewrite_spec_text(fn_rec["clauses_text"], pref, exps, umap, cl_binders, msrc, fn_rec["line"])
            new_impls = {}
            for k, im in fn_rec["impls"].items():
                rew_extra = [
                    _rewrite_spec_text(ec, pref, exps, umap, _collect_local_binders(ec, fn_params), msrc, im["first_line"])
                    for ec in im["extra_clauses"]
                ]
                if im.get("hl"):
                    rew_lines = _rewrite_hl_lines(im["lines"], im["first_line"], pref, exps, umap, msrc)
                else:
                    rew_lines = _rewrite_asm_lines(im["lines"], im["first_line"], fn_params, pref, exps, umap, msrc)
                new_impls[k] = dict(im, extra_clauses=rew_extra, lines=rew_lines)
            new_fn = dict(
                fn_rec,
                name=new_name,
                symbol=new_sym,
                params_text=rew_params,
                raw_params_text=fn_rec.get("raw_params_text", fn_rec["params_text"]),
                clauses_text=rew_clauses,
                impls=new_impls,
            )
            merged_fns.append(new_fn)
            merged_fns_by_name[new_name] = new_fn
            if mkey == ROOT_KEY:
                root_fns.append(new_fn)

    if len(order) > 1:
        root_spec_names = {
            name for kind, name, _, _ in root_mod["parsed"]["spec_defs"]
            if kind in ("const", "def")
        }
        merged_spec_defs = _unify_identical_spec_defs(
            merged_spec_defs, root_spec_names,
            merged_fns, merged_hl_inlines, merged_inlines, pretty_names,
        )

    _lower_all_hl(
        merged_fns, merged_data, src,
        c_abi_fn=c_abi_fn, inlines=merged_inlines, hl_inlines=merged_hl_inlines,
        own={f["name"] for f in root_fns},
        file_consts=_extract_scalar_consts(merged_spec_defs),
        pretty_names=pretty_names,
        spec_def_names=_extract_spec_def_names(merged_spec_defs, pretty_names),
    )
    return {
        "spec_defs": merged_spec_defs,
        "data": merged_data,
        "inlines": [(a, r, l) for a, r, l in merged_inlines if not ode_hl.is_hl_inline(r)],
        "hl_inlines": merged_hl_inlines,
        "fns": merged_fns,
        "fns_by_name": merged_fns_by_name,
        "root_fns": root_fns,
        "pretty_names": pretty_names,
    }


def parsed_for_auditable_inline(parsed, inl_rec, src="<ode>"):
    """Build a standalone single-fn `parsed` view for verifying a contracted non-`const`/non-`var` `inline fn`."""
    raw_impls = {}
    for k, im in inl_rec["impls"].items():
        raw_impls[k] = dict(im, lines=list(im["lines"]), extra_clauses=list(im["extra_clauses"]))
    synth_fn = {
        "name": inl_rec["name"],
        "symbol": inl_rec["name"],
        "params_text": inl_rec["params_text"],
        "raw_params_text": inl_rec["raw_params_text"],
        "clauses_text": inl_rec["clauses_text"],
        "line": inl_rec["line"],
        "impls": raw_impls,
    }
    fns_list = [synth_fn]
    other_inlines = [x for x in parsed.get("hl_inlines", ()) if x["name"] != inl_rec["name"]]
    _lower_all_hl(
        fns_list, parsed["data"], src,
        c_abi_fn=inl_rec["name"],
        inlines=parsed.get("inlines", ()),
        hl_inlines=other_inlines,
        file_consts=_extract_scalar_consts(parsed.get("spec_defs")),
        spec_def_names=_extract_spec_def_names(parsed.get("spec_defs"), parsed.get("pretty_names")),
    )
    return {
        "spec_defs": list(parsed["spec_defs"]),
        "data": list(parsed["data"]),
        "inlines": list(parsed.get("inlines", ())),
        "hl_inlines": other_inlines,
        "fns": fns_list,
        "fns_by_name": {synth_fn["name"]: synth_fn},
        "root_fns": fns_list,
        "pretty_names": dict(parsed.get("pretty_names", {})),
    }


def _select_impl(fn_rec, target_key, src="<ode>"):
    """Select the `for <arch>[:variant]` block matching `target_key` (or None if contract-only)."""
    impls = fn_rec["impls"]
    if not impls:
        return None
    picked = None
    if target_key is None:
        if len(impls) == 1:
            picked = next(iter(impls.values()))
        else:
            raise UnifiedErr(
                f"{src}: `fn {fn_rec['name']}` has multiple targets ({', '.join(impls)}); specify `--target`"
            )
    elif target_key in impls:
        picked = impls[target_key]
    else:
        # If `target_key` has a variant like `x86_64:avx512`, fall back to base `x86_64` for helpers without that variant
        base = target_key.split(":", 1)[0]
        if base in impls:
            picked = impls[base]
    if picked is not None and picked.get("hl_err"):
        raise UnifiedErr(picked["hl_err"])
    return picked


def _contract_text_for(fn_rec, impl, include_calling=False, src="<ode>"):
    """Build a `contract SYM(params) { ... }` block for `fn_rec` and optional `impl`."""
    parts = []
    if fn_rec["clauses_text"]:
        parts.append(fn_rec["clauses_text"])
    if impl is not None:
        for cl in impl["extra_clauses"]:
            parts.append(cl)
        if include_calling and impl["calling_text"] is not None:
            parts.append(impl["calling_text"])
    header_clauses = "\n".join(
        _strip_line_comment(ln)
        for chunk in ([fn_rec["clauses_text"]] + (list(impl["extra_clauses"]) if impl is not None else []))
        for ln in str(chunk).splitlines()
    )
    m_sw = re.search(r"(?m)^\s*writes\s+([A-Za-z_]\w*)\s*\[", header_clauses)
    if m_sw:
        rnm = m_sw.group(1)
        raise UnifiedErr(
            f"{src}: line {fn_rec['line']}: function header `writes` takes a whole buffer name (`writes {rnm}`), "
            f"not a slice — use `writes {rnm}` to grant write permission, `ensures {rnm} = f(...)` for the result, "
            f"and `writes {rnm}[.. i] = f(...)` inside a loop header"
        )
    param_list = ode_hl.parse_param_list(fn_rec.get("raw_params_text", fn_rec["params_text"]))
    pnames = {nm for nm, _ in param_list}
    ptypes = {nm: ty for nm, ty in param_list}
    for m_q in re.finditer(r"(?<!\.)\b([A-Za-z_]\w*)\s*\.\s*([A-Za-z_]\w*)\b(?!\.)", header_clauses):
        q_lhs, q_rhs = m_q.group(1), m_q.group(2)
        if q_lhs in pnames:
            pty = ptypes.get(q_lhs, "")
            if q_rhs in ("u32", "u64", "u32x4", "u32x16") and ("bytes" in pty or re.search(r"\bu32\b", pty)):
                raise UnifiedErr(
                    f"{src}: line {fn_rec['line']}: `{q_lhs}.{q_rhs}` is a code memory accessor, not contract specification syntax "
                    f"(in contracts use byte indexing `{q_lhs}[i]` or a specification `def` such as `u32_le`/`u64_le`)"
                )
            continue
        if q_lhs == "result":
            continue
        raise UnifiedErr(
            f"{src}: line {fn_rec['line']}: unknown module alias `{q_lhs}` in `{q_lhs}.{q_rhs}` "
            f"(add `use {q_lhs} = \"<52-char-digest>\"` at the top of the file, or remove the `{q_lhs}.` prefix for a local `def`)"
        )
    joined_clauses = "\n".join(parts)
    _lint_requires_alignment(joined_clauses, fn_rec, src)
    if not re.search(r"(?m)^\s*(?:returns|ensures|writes)\b", joined_clauses):
        rt = fn_rec.get("ret_ty")
        if rt in ("u8", "u32", "u64"):
            raise UnifiedErr(
                f"{src}: line {fn_rec['line']}: `fn {fn_rec['name']}` declares `-> {rt}` without a postcondition "
                f"(add `returns <spec_expr>`)"
            )
        raise UnifiedErr(
            f"{src}: line {fn_rec['line']}: `fn {fn_rec['name']}` contract must include a postcondition "
            f"(`returns <expr>`, `ensures <buf> = <expr>`, or `writes <buf>`)"
        )
    body = "\n    ".join(parts)
    return f"contract {fn_rec['symbol']}({fn_rec['params_text']}) {{\n    {body}\n}}"


def _validate_generated_spec(full, src="<ode>"):
    """Validate generated combined contract text via `ode.Spec`, clarifying generated line numbers."""
    try:
        return ode.Spec(full)
    except ode.Err as exc:
        msg = str(exc)
        m = re.match(r"^line\s+(\d+):\s*(.*)$", msg)
        if m:
            gln = int(m.group(1))
            flines = full.splitlines()
            snippet = flines[gln - 1].strip() if 1 <= gln <= len(flines) else ""
            snip_s = f" (`{snippet[:100]}`)" if snippet else ""
            raise ode.Err(f"{src} (generated spec line {gln}{snip_s}): {m.group(2)}") from exc
        raise


def extract_spec(parsed, target_key=None, fn_name=None, include_calling=False, src="<ode>", fn_names=None):
    """Extract Ode specification text from a parsed unified `.ode` file.

    - If `fn_name` is given: emits `spec_defs` + ONLY `fn_name`'s contract (used by `ode canon`).
    - If `fn_name` is None: emits `spec_defs` + contracts for every `fn` that has an implementation
      for `target_key` (filtered to `fn_names` when given, pruning unreachable imported functions).
    - When `include_calling=False` (for `.ocl` canonicalization): `calling { ... }` is NEVER emitted.
    """
    blocks = list(parsed["spec_defs"])
    if fn_name is not None:
        if fn_name not in parsed["fns_by_name"]:
            # Also allow lookup by linker symbol
            matches = [f for f in parsed["fns"] if f["symbol"] == fn_name]
            if not matches:
                raise UnifiedErr(f"{src}: function `{fn_name}` not found (have: {', '.join(f['name'] for f in parsed['fns'])})")
            fn_rec = matches[0]
        else:
            fn_rec = parsed["fns_by_name"][fn_name]
        impl = _select_impl(fn_rec, target_key, src)
        if target_key is not None and fn_rec["impls"] and impl is None:
            raise UnifiedErr(
                f"{src}: `fn {fn_rec['name']}` has no implementation for target `{target_key}` "
                f"(have: {', '.join(fn_rec['impls'])})"
            )
        ctext = _contract_text_for(fn_rec, impl, include_calling=include_calling, src=src)
        blocks.append(ctext)
        full = "\n\n".join(blocks) + "\n"
        # Validate via kcheck/ode.py immediately so contract errors report cleanly
        _validate_generated_spec(full, src=src)
        return full, fn_rec["symbol"]

    keep_set = set(fn_names) if fn_names is not None else None
    spec_errs = []
    for fn_rec in parsed["fns"]:
        if keep_set is not None and fn_rec["name"] not in keep_set and fn_rec["symbol"] not in keep_set:
            continue
        if fn_rec.get("compiled_lib") is not None:
            lib = fn_rec["compiled_lib"]
            if include_calling:
                for _, h_contract in lib["helper_contracts"]:
                    blocks.append(h_contract)
            try:
                blocks.append(_contract_text_for(fn_rec, None, include_calling=False, src=src))
            except UnifiedErr as exc:
                spec_errs.append((fn_rec["name"], str(exc)))
            continue
        impl = _select_impl(fn_rec, target_key, src)
        if target_key is not None and fn_rec["impls"] and impl is None:
            continue
        try:
            blocks.append(_contract_text_for(fn_rec, impl, include_calling=include_calling, src=src))
        except UnifiedErr as exc:
            spec_errs.append((fn_rec["name"], str(exc)))
    if spec_errs:
        head = spec_errs[0][1]
        tail = "".join(f"\n\nalso, in fn `{nm}`:\n{msg}" for nm, msg in spec_errs[1:])
        raise UnifiedErr(head + tail)
    full = "\n\n".join(blocks) + "\n"
    _validate_generated_spec(full, src=src)
    return full, None


def target_source_view(parsed, target_key, src="<ode>"):
    """Return `(arch, data_list, inline_blocks, fns_list)` for `target_key`, ready for `odec`."""
    base_arch = target_key.split(":", 1)[0] if target_key else None
    if base_arch is None:
        arches = sorted({im["arch"] for f in parsed["fns"] for im in f["impls"].values()})
        if len(arches) != 1:
            raise UnifiedErr(
                f"{src}: source implements multiple architectures ({', '.join(arches)}); pass `--target`"
            )
        base_arch = arches[0]
        target_key = base_arch

    if base_arch not in TARGETS:
        raise UnifiedErr(f"{src}: unsupported target `{base_arch}`")

    data_out = [(nm, words) for darch, nm, words in parsed["data"] if darch is None or darch == base_arch]
    inlines_out = [(raw, lno) for iarch, raw, lno in parsed["inlines"] if iarch is None or iarch == base_arch]
    fns_out = []
    for fn_rec in parsed["fns"]:
        impl = _select_impl(fn_rec, target_key, src)
        if impl is None:
            continue
        fns_out.append((fn_rec["name"], fn_rec["symbol"], impl["lines"], impl["first_line"]))
    if not fns_out:
        raise UnifiedErr(f"{src}: no `fn` implementation found for target `{target_key}`")
    return base_arch, data_out, inlines_out, fns_out
