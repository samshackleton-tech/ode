"""The prover of whole programs, and the programs `_start` that Bob makes with it. Nothing here is relied on: the verifiers read
the file that comes out.
"""

import math
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck"),
          os.path.join(ROOT, "arm64"), os.path.join(ROOT, "core"), os.path.join(ROOT, "advice")):
    if d not in sys.path:
        sys.path.insert(0, d)

import kdecode
import obj as arm64_obj
import ode_audit
import ode_canon
import ode_link
import statement
from delivered import File, contract_of
import klin
import kprove
import table as isa_table

# Import core/asm.py and arm64/asm.py explicitly so sys.path order cannot collide them.
import importlib.util as _ilu
_x86_asm_spec = _ilu.spec_from_file_location("x86_asm", os.path.join(ROOT, "core", "asm.py"))
x86_asm = _ilu.module_from_spec(_x86_asm_spec)
_x86_asm_spec.loader.exec_module(x86_asm)

_arm_asm_spec = _ilu.spec_from_file_location("arm64_asm", os.path.join(ROOT, "arm64", "asm.py"))
arm64_asm = _ilu.module_from_spec(_arm_asm_spec)
_arm_asm_spec.loader.exec_module(arm64_asm)

M64 = 1 << 64
W32 = 1 << 32
RSP = 4
LINK = 30

X86_REGS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
            "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
ARM_REGS = [f"x{i}" if i != 4 else "sp" for i in range(31)] + ["x4"]


# ---------------------------------------------------------------------------
# Sparse-trimmed linear rows matching `proof-core/Arithmetic.lean`
# ---------------------------------------------------------------------------

def _trim(cs):
    cs = list(cs)
    while cs and cs[-1] == 0:
        cs.pop()
    return tuple(cs)


def r_const(k):
    return (int(k), ())


def r_var(j):
    return (0, (0,) * j + (1,))


def r_add(a, b):
    n = max(len(a[1]), len(b[1]))
    cs = [
        (a[1][i] if i < len(a[1]) else 0) + (b[1][i] if i < len(b[1]) else 0)
        for i in range(n)
    ]
    return (a[0] + b[0], _trim(cs))


def r_sub(a, b):
    n = max(len(a[1]), len(b[1]))
    cs = [
        (a[1][i] if i < len(a[1]) else 0) - (b[1][i] if i < len(b[1]) else 0)
        for i in range(n)
    ]
    return (a[0] - b[0], _trim(cs))


def r_scale(m, a):
    if m == 0:
        return (0, ())
    return (m * a[0], _trim(m * x for x in a[1]))


def r_neg(g):
    return (-g[0] - 1, _trim(-x for x in g[1]))


def r_as_const(r):
    return r[0] if not r[1] else None


def r_sp_base(r):
    if len(r[1]) >= 1 and r[1][0] == 1:
        return r_sub(r, r_var(0))
    return None


def r_sp_off(r):
    b = r_sp_base(r)
    return r_as_const(b) if b is not None else None


def r_subst(vals, r):
    acc = r_const(r[0])
    for j, c in enumerate(r[1]):
        if c:
            vj = vals.get(j, r_var(j))
            acc = r_add(acc, r_scale(c, vj))
    return acc


def r_fmt(r):
    """Format `(const, coeffs_tuple)` as canonical sparse `CONST [COL:COEF ...]`."""
    nz = [f"{i}:{x}" for i, x in enumerate(r[1]) if x]
    if not nz:
        return str(r[0])
    return str(r[0]) + " " + " ".join(nz)


def _row_to_lin(r):
    return klin.Lin([(j, a) for j, a in enumerate(r[1]) if a], r[0])


def _raw_to_row(raw):
    d, k = raw
    if not d:
        return (k, ())
    mx = max(d.keys())
    return (k, _trim(d.get(j, 0) for j in range(mx + 1)))


def _derive_refute(facts, extra):
    """Find a verified Farkas/Gomory refutation of `facts + extra`, returning `(starts, steps)`."""
    all_rows = list(facts) + list(extra)
    system = [_row_to_lin(r) for r in all_rows]
    # Check direct negative constant first.
    for r in all_rows:
        if not r[1] and r[0] < 0:
            return ([r], [])
    got = kprove.derive(system)
    if got is None:
        return None
    starts_raw, steps_raw = got
    starts = [_raw_to_row(sr) for sr in starts_raw]
    # Every start row must be in `all_rows`; filter/validate against exact set.
    known = set(all_rows)
    if not all(s in known for s in starts):
        return None
    sim = list(starts)
    steps = []
    for i, a, j, b in steps_raw:
        p, q = sim[i], sim[j]
        comb = r_add(r_scale(a, p), r_scale(b, q))
        g = 0
        for c in comb[1]:
            g = math.gcd(g, abs(c))
        d = g if g > 1 else 1
        if d > 1:
            comb = (comb[0] // d, _trim(c // d for c in comb[1]))
        sim.append(comb)
        steps.append((i, a, j, b, d))
    if not sim or sim[-1][1] or sim[-1][0] >= 0:
        return None
    return (starts, steps)


def _entail(facts, goal, items):
    if not goal[1] and goal[0] >= 0:
        return
    if goal in facts:
        return
    pf = _derive_refute(facts, [r_neg(goal)])
    if pf is None:
        raise RuntimeError(f"exec-prover: cannot prove linear goal {r_fmt(goal)} >= 0")
    items.append(("q", pf[0], pf[1]))


def _entail_eq(facts, a, b, items):
    _entail(facts, r_sub(a, b), items)
    _entail(facts, r_sub(b, a), items)


def _reg_idx(arm, name):
    tbl = ARM_REGS if arm else X86_REGS
    if name in tbl:
        return tbl.index(name)
    for t in (X86_REGS, ARM_REGS):
        if name in t:
            return t.index(name)
    raise ValueError(f"unknown register `{name}`")


def _sys_nr_reg(arm): return 8 if arm else 0
def _sys_arg0(arm): return 0 if arm else 7
def _sys_arg1(arm): return 1 if arm else 6
def _sys_arg2(arm): return 2
def _sys_ret_reg(arm): return 0
def _sys_read_nr(arm): return 63 if arm else 0
def _sys_write_nr(arm): return 64 if arm else 1
def _sys_exit_nr(arm): return 94 if arm else 231


def _match_pat(pat, ins, bind):
    if isinstance(pat, list):
        if not isinstance(ins, list) or len(pat) != len(ins):
            return False
        return all(_match_pat(p, x, bind) for p, x in zip(pat, ins))
    if pat in (".D", ".S", ".B", ".P"):
        if not isinstance(ins, str) or not ins.startswith("."):
            return False
        k = pat[1:]
        v = ins[1:]
        if k in bind and bind[k] != v:
            return False
        bind[k] = v
        return True
    if pat in ("I", "J", "K", "L", "N"):
        if not isinstance(ins, str):
            return False
        if pat in bind and bind[pat] != ins:
            return False
        bind[pat] = ins
        return True
    return pat == ins


def _match_table_row(trows, row_text):
    ins = isa_table.parse_row(row_text)
    for row in trows:
        bind = row.match(ins)
        if bind is not None:
            return row, bind
    raise RuntimeError(f"no table row matches `{row_text}`")


def _parse_eff_expr(s):
    s = s.strip()
    if re.fullmatch(r"\d+", s):
        return ("num", int(s))
    m = re.fullmatch(r"([A-Za-z_]\w*)\((.*)\)", s)
    if m:
        fn = m.group(1)
        inner = m.group(2).strip()
        args = []
        if inner:
            depth = 0
            cur = []
            for ch in inner:
                if ch == "(":
                    depth += 1
                    cur.append(ch)
                elif ch == ")":
                    depth -= 1
                    cur.append(ch)
                elif ch == "," and depth == 0:
                    args.append(_parse_eff_expr("".join(cur)))
                    cur = []
                else:
                    cur.append(ch)
            if cur:
                args.append(_parse_eff_expr("".join(cur)))
        return ("call", fn, args)
    return ("name", s)


def _parse_eff_stmts(eff_text):
    out = []
    for part in eff_text.split(";"):
        s = part.strip()
        if not s or s == "nothing":
            continue
        if s == "syscall":
            out.append(("syscall",))
        elif s.startswith("call "):
            rest = s[5:].strip()
            if " link " in rest:
                tgt, _, lnk = rest.partition(" link ")
                out.append(("call", tgt.strip(), lnk.strip()))
            else:
                out.append(("call", rest, None))
        elif s.startswith("jump "):
            rest = s[5:].strip()
            if " if not " in rest:
                tgt, _, fl = rest.partition(" if not ")
                out.append(("jump", tgt.strip(), (fl.strip(), False)))
            elif " if " in rest:
                tgt, _, fl = rest.partition(" if ")
                out.append(("jump", tgt.strip(), (fl.strip(), True)))
            else:
                out.append(("jump", rest, None))
        elif "=" in s:
            lhs, _, rhs = s.partition("=")
            out.append(("set", lhs.strip(), _parse_eff_expr(rhs)))
        else:
            raise RuntimeError(f"unsupported effect `{s}` in `_start`")
    return out


def _sexpr_to_str(e):
    return "(" + " ".join(_sexpr_to_str(x) for x in e) + ")" if isinstance(e, list) else str(e)


def _sym_var_name(j):
    return f"_v{j}"


def _parse_sym_var(x):
    if not isinstance(x, str) or not x.startswith("_v"):
        return None
    rest = x[2:]
    if not rest or not rest.isdigit():
        return None
    j = int(rest)
    return j if x == f"_v{j}" else None


def _row_side_sexpr(pos, r):
    acc = None
    for j, c in enumerate(r[1]):
        k = c if pos else -c
        if k > 0:
            term = ["name", _sym_var_name(j)] if k == 1 else ["bin", "*", ["num", str(k)], ["name", _sym_var_name(j)]]
            acc = term if acc is None else ["bin", "+", acc, term]
    kc = r[0] if pos else -r[0]
    if kc > 0:
        term = ["num", str(kc)]
        acc = term if acc is None else ["bin", "+", acc, term]
    return acc


def _row_to_sexpr_node(r):
    pos_e = _row_side_sexpr(True, r)
    if pos_e is None:
        pos_e = ["num", "0"]
    neg_e = _row_side_sexpr(False, r)
    return pos_e if neg_e is None else ["bin", "-", pos_e, neg_e]


def _row_to_sexpr_str(r):
    return _sexpr_to_str(_row_to_sexpr_node(r))


def _subst_sexpr_node(sub, bound, e):
    if not isinstance(e, list) or not e:
        return e
    h = e[0]
    if h == "num":
        return e
    if h == "name" and len(e) == 2:
        x = e[1]
        if x in bound:
            return e
        return sub.get(x, e)
    if h == "bin" and len(e) == 4:
        return ["bin", e[1], _subst_sexpr_node(sub, bound, e[2]), _subst_sexpr_node(sub, bound, e[3])]
    if h in ("ifx", "slice") and len(e) == 4:
        return [h, _subst_sexpr_node(sub, bound, e[1]), _subst_sexpr_node(sub, bound, e[2]), _subst_sexpr_node(sub, bound, e[3])]
    if h == "index" and len(e) == 3:
        return ["index", _subst_sexpr_node(sub, bound, e[1]), _subst_sexpr_node(sub, bound, e[2])]
    if h == "call" and len(e) >= 2:
        return ["call", e[1]] + [_subst_sexpr_node(sub, bound, a) for a in e[2:]]
    if h in ("list", "with"):
        return [h] + [_subst_sexpr_node(sub, bound, a) for a in e[1:]]
    if h == "let" and len(e) == 4:
        return ["let", e[1], _subst_sexpr_node(sub, bound, e[2]), _subst_sexpr_node(sub, bound | {e[1]}, e[3])]
    if h == "each" and len(e) == 5:
        return ["each", _subst_sexpr_node(sub, bound | {e[2]}, e[1]), e[2],
                _subst_sexpr_node(sub, bound, e[3]), _subst_sexpr_node(sub, bound, e[4])]
    if h == "record":
        return ["record"] + [[p[0], _subst_sexpr_node(sub, bound, p[1])] for p in e[1:]]
    if h == "field" and len(e) == 3:
        return ["field", _subst_sexpr_node(sub, bound, e[1]), e[2]]
    return e


def _is_nonneg_num(e):
    return isinstance(e, list) and len(e) == 2 and e[0] == "num" and e[1].isdigit()


def _is_lin_sexpr(e):
    if not isinstance(e, list) or not e:
        return False
    h = e[0]
    if h == "num":
        return _is_nonneg_num(e)
    if h == "name":
        return len(e) == 2 and _parse_sym_var(e[1]) is not None
    if h == "call":
        return len(e) == 3 and e[1] == "len" and e[2] == ["name", "stdin"]
    if h == "bin" and len(e) == 4:
        if e[1] in ("+", "-"):
            return _is_lin_sexpr(e[2]) and _is_lin_sexpr(e[3])
        if e[1] == "*":
            return ((_is_nonneg_num(e[2]) and _is_lin_sexpr(e[3]))
                    or (_is_lin_sexpr(e[2]) and _is_nonneg_num(e[3])))
    return False


def _check_lin_sexpr(facts, e, items):
    h = e[0]
    if h == "num":
        return r_const(int(e[1]))
    if h == "name":
        j = _parse_sym_var(e[1])
        rv = r_var(j)
        _entail(facts, rv, items)
        return rv
    if h == "call" and e[1] == "len" and e[2] == ["name", "stdin"]:
        return r_var(1)
    if h == "bin":
        op = e[1]
        if op == "+":
            return r_add(_check_lin_sexpr(facts, e[2], items), _check_lin_sexpr(facts, e[3], items))
        if op == "-":
            ra = _check_lin_sexpr(facts, e[2], items)
            rb = _check_lin_sexpr(facts, e[3], items)
            d = r_sub(ra, rb)
            _entail(facts, d, items)
            return d
        if op == "*":
            if _is_nonneg_num(e[2]):
                return r_scale(int(e[2][1]), _check_lin_sexpr(facts, e[3], items))
            if _is_nonneg_num(e[3]):
                return r_scale(int(e[3][1]), _check_lin_sexpr(facts, e[2], items))
    raise RuntimeError(f"exec-prover: non-linear spec expr `{e}`")


def _spec_expr_eq(facts, e1, e2, items):
    if e1 == e2:
        return
    if _is_lin_sexpr(e1) and _is_lin_sexpr(e2):
        r1 = _check_lin_sexpr(facts, e1, items)
        r2 = _check_lin_sexpr(facts, e2, items)
        _entail_eq(facts, r1, r2, items)
        return
    if isinstance(e1, list) and isinstance(e2, list) and len(e1) == len(e2) and e1[0] == e2[0]:
        h = e1[0]
        if h == "call" and e1[1] == e2[1]:
            for a, b in zip(e1[2:], e2[2:]):
                _spec_expr_eq(facts, a, b, items)
            return
        if h in ("slice", "index", "list"):
            for a, b in zip(e1[1:], e2[1:]):
                _spec_expr_eq(facts, a, b, items)
            return
        if h == "bin" and e1[1] == e2[1]:
            _spec_expr_eq(facts, e1[2], e2[2], items)
            _spec_expr_eq(facts, e1[3], e2[3], items)
            return
    raise RuntimeError(f"exec-prover: specExprEq mismatch `{_sexpr_to_str(e1)}` vs `{_sexpr_to_str(e2)}`")


def _check_spec_cond(facts, cond, want, items):
    op = cond[1]
    ra = _check_lin_sexpr(facts, cond[2], items)
    rb = _check_lin_sexpr(facts, cond[3], items)
    if op == "==":
        if want:
            _entail_eq(facts, ra, rb, items)
        else:
            _entail(facts, r_sub(r_sub(ra, rb), r_const(1)), items)
    elif op == "<=":
        if want:
            _entail(facts, r_sub(rb, ra), items)
        else:
            _entail(facts, r_sub(r_sub(ra, rb), r_const(1)), items)
    elif op == "<":
        if want:
            _entail(facts, r_sub(r_sub(rb, ra), r_const(1)), items)
        else:
            _entail(facts, r_sub(ra, rb), items)
    else:
        raise RuntimeError(f"exec-prover: unsupported efold condition `{cond}`")


def _is_identity_byte_def(defs, id_fn, sz):
    if not defs or id_fn not in defs:
        return False
    params, body = defs[id_fn]
    if len(params) != 1 or not isinstance(body, list) or len(body) != 5 or body[0] != "each":
        return False
    p = params[0]
    bd, iv, lo, hi = body[1], body[2], body[3], body[4]
    if p == iv or lo != ["num", "0"] or hi != ["num", str(sz)]:
        return False
    if isinstance(bd, list) and len(bd) == 3 and bd[0] == "index":
        return bd[1] == ["name", p] and bd[2] == ["name", iv]
    if isinstance(bd, list) and len(bd) == 4 and bd[0] == "call":
        g = bd[1]
        if bd[2] != ["name", p] or bd[3] != ["name", iv] or g not in defs:
            return False
        gp, gb = defs[g]
        return (len(gp) == 2 and gp[0] != gp[1]
                and gb == ["index", ["name", gp[0]], ["name", gp[1]]])
    return False


def _peel_bytes_of(peel, node):
    if not peel:
        return node
    if isinstance(node, list) and len(node) == 3 and node[0] == "call" and node[1] == "bytes_of":
        return node[2]
    raise RuntimeError(f"exec-prover: expected `(call bytes_of ...)`, got `{_sexpr_to_str(node)}`")


def _apply_fold(defs, s, pc, off, def_name, branch, peel, target_str, let_w, items):
    target_node = statement.parse_forms(target_str)[0]
    br_s = "true" if branch else "false"
    peel_s = "true" if peel else "false"
    if let_w is None:
        items.append(f"efold {pc} {off} {def_name} {br_s} {peel_s} {target_str}")
    else:
        items.append(("efold", pc, off, def_name, br_s, peel_s, target_str, let_w))
    pos = next(i for i, sp in enumerate(s["spans"]) if sp[0] == "specBytes" and sp[1] == off)
    _, _, sz, cur_str = s["spans"][pos]
    cur_inner = _peel_bytes_of(peel, statement.parse_forms(cur_str)[0])
    tgt_inner = _peel_bytes_of(peel, target_node)
    arg_nodes = tgt_inner[2:]
    for a in arg_nodes:
        if a != ["name", "stdin"]:
            _check_lin_sexpr(s["facts"], a, items)
    params, body = defs[def_name]
    inst = _subst_sexpr_node(dict(zip(params, arg_nodes)), set(), body)
    _check_spec_cond(s["facts"], inst[1], branch, items)
    body0 = inst[2] if branch else inst[3]
    if let_w is not None:
        lv = body0[1]
        num_e, k = body0[2][2], int(body0[2][3][1])
        _entail(s["facts"], let_w, items)
        num_row = _check_lin_sexpr(s["facts"], num_e, items)
        kw = r_scale(k, let_w)
        _entail(s["facts"], r_sub(num_row, kw), items)
        _entail(s["facts"], r_sub(r_add(kw, r_const(k - 1)), num_row), items)
        body1 = _subst_sexpr_node({lv: _row_to_sexpr_node(let_w)}, set(), body0[3])
    else:
        body1 = body0
    _spec_expr_eq(s["facts"], body1, cur_inner, items)
    new_spans = list(s["spans"])
    new_spans[pos] = ("specBytes", off, sz, target_str)
    s2 = dict(s)
    s2["spans"] = new_spans
    return s2


def parse_exec_contract_params(order):
    """What the contract of a program says: (its stack, the most bytes of input or None, what it writes)."""
    body = re.search(r"(?ms)^\s*executable\s*\{(.*?)\}", order.decode("utf-8"))
    if not body:
        raise ValueError("missing `executable { ... }` block in `.acc` contract")
    stack = re.search(r"(?m)^\s*stack\s*\(\s*(\d+)\s*\)\s*$", body[1])
    most = re.search(r"(?m)^\s*requires\s+stdin\.len\s*<=\s*(\d+)\s*$", body[1])
    writes = re.search(r"(?m)^\s*ensures\s+stdout\s*==\s*(.+?)\s*$", body[1])
    if not stack or not writes:
        raise ValueError("the contract of a program needs a constant `stack(N)` and `ensures stdout == ...`")
    return int(stack[1]), int(most[1]) if most else None, writes[1]


def _definitions_of(order):
    """The definitions in the contract of a program."""
    return re.split(r"(?m)^\s*executable\s*\{", order.decode("utf-8"), maxsplit=1)[0]


def _beside(target, contracts, order):
    """The contracts that functions have to keep, beside that of the program: {function: (its `assume` line, the lines of its
    contract)}, and the lines of all definitions, {name: line}. One that says the same as another has its name."""
    head = _definitions_of(order)
    texts = {name: text.decode("utf-8") if isinstance(text, bytes) else text for name, text in dict(contracts).items()}
    definitions, out = {line.split()[1]: line for line in statement.definitions(head)}, {}
    for name, (text, names) in ode_audit.assumed(texts, head).items():
        (assume, *lines), theirs = statement.assumed_lines(name, text, names, target == "arm64")
        out[name] = assume, lines
        definitions = theirs | definitions
    return out, definitions


def start_file(target, start, order, contracts, evidence):
    """A program: `_start` as it was assembled, its contract, and its proof, which relies on these contracts of what it calls."""
    file = File(target, File.of(start).functions, order)
    beside, definitions = _beside(target, contracts, order)
    own = {line.split()[1] for line in statement.definitions(_definitions_of(order))}
    return file.with_proof(*(beside[name][0] for name in file.needs), "fn _start", *(line for name, line in definitions.items() if name not in own),
                           *evidence.splitlines())


def proved(target, order, contracts, start, places, directives=None):
    """The program `_start`, as it was assembled, with a proof that it keeps the contract `order` when the functions that it calls keep theirs,
    `contracts` ({symbol: text}). `places` says what holds at its loops."""
    stack, limit, output = parse_exec_contract_params(order)
    evidence = prove_start_elf(start, target, stack, limit, _expr_to_sexpr(output), parse_callee_contracts_from_ocl(target, contracts, order), places,
                               defs=parse_defs_from_ocl(target, order, contracts), directives_by_pc=directives)
    return start_file(target, start, order, contracts, evidence)


def symbol_of(data):
    """The name of the function that an object file delivers, from the contract in it."""
    return ode_canon.accord_symbol(ode_canon.contract_id(contract_of(data)))


def part(target, order, requires, own, *made):
    """Bob's part of a program: `_start`, `made` = (object, places[, directives]), with his own functions, the object files `own`, inside. It requires
    functions that keep the contracts `requires` ({symbol: text})."""
    contracts = dict(requires) | {symbol_of(data): contract_of(data) for data in own}
    return ode_link.joined([proved(target, order, contracts, *made).bytes(), *own], requires=requires)


def parse_defs_from_ocl(target, order, contracts=()):
    """The definitions of a program's contract and of those that it relies on: {name: (parameters, body)}."""
    defs = {}
    for line in _beside(target, contracts, order)[1].values():
        left, _, right = line.partition(" = ")
        _, name, *params = left.split()
        defs[name] = params, statement.parse_forms(right)[0]
    return defs


def _subst_simple_sexpr(sub, sexp_str):
    """Substitute `(name X)` inside a simple `(call ...)` S-expression string."""
    node = statement.parse_forms(sexp_str)[0]
    def go(e):
        if isinstance(e, list) and len(e) == 2 and e[0] == "num":
            return f"(num {e[1]})"
        if isinstance(e, list) and len(e) == 2 and e[0] == "name":
            if e[1] not in sub:
                raise RuntimeError(f"cannot substitute `{e[1]}`")
            return sub[e[1]]
        if isinstance(e, list) and len(e) >= 2 and e[0] == "call":
            return "(call " + e[1] + (" " + " ".join(go(a) for a in e[2:]) if len(e) > 2 else "") + ")"
        raise RuntimeError(f"cannot substitute `{e}`")
    return go(node)


def _format_eplace(arm, pl, intern_row):
    tbl = ARM_REGS if arm else X86_REGS
    # Define every row needed by this `eplace` BEFORE the `eplace` header (`d` closes `inPlace`).
    pre = []
    fact_ids = [intern_row(f, pre) for f in pl["facts"]]
    inpos_id = intern_row(pl["stdin_pos"], pre)
    dec_id = intern_row(pl["decreases"], pre)
    out_id = None
    if pl.get("stdout_run") is not None:
        ex, sz, row = pl["stdout_run"]
        out_id = (sz, ex, intern_row(row, pre))
    span_recs = []
    for sp in pl["spans"]:
        if sp[0] == "stdinSlice":
            _, off, st, ln = sp
            span_recs.append(("in", off, intern_row(st, pre), intern_row(ln, pre)))
        else:
            _, off, sz, ex = sp
            span_recs.append(("sp", off, sz, ex))
    lines = pre + [
        f"eplace {pl['pc']} {pl['nvars']} {pl['sp_off']} "
        f"{'true' if pl['failed'] else 'false'} {'true' if pl['stdin_eof'] else 'false'}"
    ]
    if pl["keep"]:
        lines.append("ekeep " + " ".join(tbl[r] for r in pl["keep"]))
    for r, vid in pl["loop_vars"]:
        lines.append(f"eloop {tbl[r]} {vid}")
    for fid in fact_ids:
        lines.append(f"efact {fid}")
    lines.append(f"einpos {inpos_id}")
    lines.append(f"edec {dec_id}")
    if out_id is not None:
        sz, ex, rid = out_id
        lines.append(f"eout {sz} {ex} | {rid}")
    for sp in span_recs:
        if sp[0] == "in":
            _, off, st_id, ln_id = sp
            lines.append(f"espan_in {off} {st_id} {ln_id}")
        else:
            _, off, sz, ex = sp
            lines.append(f"espan_sp {off} {sz} {ex}")
    return lines


def parse_callee_contracts_from_ocl(target, contracts, order):
    """The contracts of the functions that a program calls, from their texts alone: Bob can prove `_start` before Alice has written them."""
    arm = (target == "arm64")
    arg_regs_default = [0, 1, 2, 3, 31, 5, 6, 7] if arm else [7, 6, 2, 1, 8, 9]
    keeps_default = set(range(19, 30)) if arm else {3, 5, 12, 13, 14, 15}
    out = {}
    for alias, (_, clines) in _beside(target, contracts, order)[0].items():
        kind_args, arg_regs_map, keeps = [], {}, None
        bounds, disjoint, ens, ensw = [], [], [], []
        stack = 0
        for ln in clines:
            ws = ln.split()
            tag = ws[0]
            if tag == "arg":
                nm, k = ws[1], ws[2]
                if k == "number":
                    kind_args.append((nm, "number", None))
                elif k == "bytes":
                    if ws[3].isdigit():
                        kind_args.append((nm, "bytesConst", int(ws[3])))
                    else:
                        kind_args.append((nm, "bytes", ws[3]))
                elif k == "out":
                    kind_args.append((nm, "out", int(ws[3])))
                elif k == "fixed":
                    kind_args.append((nm, "fixed", int(ws[3])))
                elif k == "inout":
                    kind_args.append((nm, "inout", int(ws[3])))
                else:
                    raise ValueError(f"unsupported callee arg `{ln}` in `{alias}`")
            elif tag == "below":
                bounds.append((ws[1], int(ws[2])))
            elif tag == "disjoint":
                disjoint.append((ws[1], ws[2], int(ws[3])))
            elif tag == "stack":
                stack = int(ws[1])
            elif tag == "in":
                arg_regs_map[ws[1]] = _reg_idx(arm, ws[2])
            elif tag == "keeps":
                keeps = {_reg_idx(arm, r) for r in ws[1:]}
            elif tag == "ensures":
                rest = ln.split(None, 2)[2]
                sexps = statement.parse_forms(rest)
                def _fmt_s(e):
                    return "(" + " ".join(_fmt_s(x) for x in e) + ")" if isinstance(e, list) else str(e)
                ens.append((ws[1], _fmt_s(sexps[0]), _fmt_s(sexps[1]), _fmt_s(sexps[2])))
            elif tag == "ensuresw":
                rest = ln.split(None, 2)[2]
                ensw.append((ws[1], None, rest.strip()))
        arg_regs = [arg_regs_map.get(nm, arg_regs_default[i]) for i, (nm, _, _) in enumerate(kind_args)]
        out[alias] = {
            "args": kind_args,
            "arg_regs": arg_regs,
            "keeps": keeps if keeps is not None else set(keeps_default),
            "stack": stack,
            "slot": 0 if arm else 8,
            "bounds": bounds,
            "disjoint": disjoint,
            "ensures": ens,
            "ensuresW": ensw,
        }
    return out


def _entry_code(path, target):
    """The instructions of `_start`, which fills the code of an object, both ways out included. (It does not end at a return.)"""
    if target == "arm64":
        return arm64_obj.read_with_needs(path, "_start")
    elf = kdecode.Elf(path)
    text, relocs = elf.bytes_of(".text"), kdecode.Named(elf)
    rows, pc = [], 0
    while pc < len(text):
        n, ins, need = kdecode.decode_with_need(text, pc, relocs, b"", 0, 0, 0, sym_size=len(text))
        rows.append((pc, pc + n, ins, need))
        pc += n
    return rows


def prove_start_elf(
    start_obj_bytes,
    target,
    spec_stack,
    spec_max_stdin,
    spec_out_sexpr,
    callees,
    places_by_pc,
    defs=None,
    directives_by_pc=None,
):
    """Deterministically prove `_start` from its assembled `.o` bytes and loop-place descriptors.

    Returns its lines, `for _start` the first.
    """
    arm = (target == "arm64")
    trows = isa_table.read(statement.TABLES[target])
    with tempfile.TemporaryDirectory(prefix="ode_prove_start_") as tmp:
        p_o = os.path.join(tmp, "start.o")
        with open(p_o, "wb") as f:
            f.write(start_obj_bytes)
        rows = _entry_code(p_o, target)

    code = {}
    for pc, nxt, ins, _ in rows:
        trow, bind = _match_table_row(trows, ins)
        code[pc] = (nxt, _parse_eff_stmts(trow.text), bind)

    items = []
    places = dict(places_by_pc)

    def eval_num(bind, e):
        if e[0] == "num":
            return e[1]
        if e[0] == "name" and e[1] in bind:
            try:
                v = int(bind[e[1]], 0)
                return v if 0 <= v < M64 else None
            except ValueError:
                return None
        return None

    def eval_signed(bind, e):
        if e[0] == "num":
            return e[1]
        if e[0] == "name" and e[1] in bind:
            try:
                return int(bind[e[1]], 0)
            except ValueError:
                return None
        return None

    def step_val(bind, s, e):
        if e[0] == "num":
            return r_const(e[1]), ("unknown",)
        if e[0] == "name":
            if e[1] == "unknown":
                return None, ("unknown",)
            nv = eval_num(bind, e)
            if nv is not None:
                return r_const(nv), ("unknown",)
            rn = bind.get(e[1], e[1])
            return s["reg"].get(_reg_idx(arm, rn)), ("unknown",)
        if e[0] == "call":
            fn, args = e[1], e[2]
            if fn == "add64":
                ra, _ = step_val(bind, s, args[0])
                rb, _ = step_val(bind, s, args[1])
                if ra is not None and rb is not None:
                    sm = r_add(ra, rb)
                    _entail(s["facts"], sm, items)
                    _entail(s["facts"], r_sub(r_const(M64 - 1), sm), items)
                    return sm, ("unknown",)
                return None, ("unknown",)
            if fn == "sub64":
                ra, _ = step_val(bind, s, args[0])
                rb, _ = step_val(bind, s, args[1])
                if ra is not None and rb is not None:
                    df = r_sub(ra, rb)
                    _entail(s["facts"], df, items)
                    _entail(s["facts"], r_sub(r_const(M64 - 1), df), items)
                    return df, ("unknown",)
                return None, ("unknown",)
            if fn == "low32":
                ra, _ = step_val(bind, s, args[0])
                if ra is not None:
                    _entail(s["facts"], ra, items)
                    _entail(s["facts"], r_sub(r_const(W32 - 1), ra), items)
                    return ra, ("unknown",)
                return None, ("unknown",)
            if fn == "at":
                ra, _ = step_val(bind, s, args[0])
                d = eval_signed(bind, args[1])
                if ra is not None:
                    sm = r_add(ra, r_const(d))
                    _entail(s["facts"], sm, items)
                    _entail(s["facts"], r_sub(r_const(M64 - 1), sm), items)
                    return sm, ("unknown",)
                return None, ("unknown",)
            if fn == "equal":
                ra, _ = step_val(bind, s, args[0])
                rb, _ = step_val(bind, s, args[1])
                return None, (("eq", ra, rb) if (ra is not None and rb is not None) else ("unknown",))
            if fn == "below":
                ra, _ = step_val(bind, s, args[0])
                rb, _ = step_val(bind, s, args[1])
                return None, (("below", ra, rb) if (ra is not None and rb is not None) else ("unknown",))
        raise RuntimeError(f"exec-prover: unsupported expr {e}")

    def copy_sym(s):
        return {
            "reg": dict(s["reg"]),
            "byte_reg": dict(s["byte_reg"]),
            "nvars": s["nvars"],
            "facts": list(s["facts"]),
            "zf": s["zf"],
            "cf": s["cf"],
            "sp_off": s["sp_off"],
            "failed": s["failed"],
            "stdin_pos": s["stdin_pos"],
            "stdin_eof": s["stdin_eof"],
            "stdout_run": s["stdout_run"],
            "spans": list(s["spans"]),
        }

    def after_sys(s, ret_row):
        s2 = copy_sym(s)
        s2["reg"][_sys_ret_reg(arm)] = ret_row
        if not arm:
            s2["reg"].pop(1, None)
            s2["reg"].pop(11, None)
        s2["byte_reg"] = {}
        s2["zf"] = ("unknown",)
        s2["cf"] = ("unknown",)
        return s2

    def check_arrival(first, pl, s, prev_dec):
        for r in pl["keep"]:
            _entail_eq(s["facts"], s["reg"][r], first["reg"][r], items)
        vals = {0: r_var(0), 1: r_var(1)}
        for r, vid in pl["loop_vars"]:
            rv = s["reg"][r]
            _entail(s["facts"], rv, items)
            _entail(s["facts"], r_sub(r_const(M64 - 1), rv), items)
            vals[vid] = rv
        for f in pl["facts"]:
            _entail(s["facts"], r_subst(vals, f), items)
        _entail_eq(s["facts"], s["stdin_pos"], r_subst(vals, pl["stdin_pos"]), items)
        pout, sout = pl.get("stdout_run"), s["stdout_run"]
        if pout is not None and sout is not None:
            _entail_eq(s["facts"], sout[2], r_subst(vals, pout[2]), items)
        elif pout is not None and sout is None:
            _entail_eq(s["facts"], r_subst(vals, pout[2]), r_const(0), items)
        vsub = {_sym_var_name(j): _row_to_sexpr_node(r) for j, r in vals.items()}
        for sp in pl["spans"]:
            if sp[0] == "specBytes":
                _, off, sz, ex_str = sp
                ex_node = _subst_sexpr_node(vsub, set(), statement.parse_forms(ex_str)[0])
                cur_str = next((x[3] for x in s["spans"] if x[0] == "specBytes" and x[1] == off and x[2] == sz), None)
                if cur_str is None:
                    raise RuntimeError(f"exec-prover: missing specBytes span at off {off} size {sz}")
                _spec_expr_eq(s["facts"], ex_node, statement.parse_forms(cur_str)[0], items)
            elif sp[0] == "stdinSlice":
                _, off, st0, ln0 = sp
                st = r_subst(vals, st0)
                ln = r_subst(vals, ln0)
                found = next(((x[2], x[3]) for x in s["spans"] if x[0] == "stdinSlice" and x[1] == off), None)
                if found is not None:
                    _entail_eq(s["facts"], found[0], st, items)
                    _entail_eq(s["facts"], found[1], ln, items)
                else:
                    _entail(s["facts"], st, items)
                    _entail(s["facts"], r_sub(r_var(1), st), items)
                    _entail_eq(s["facts"], ln, r_const(0), items)
        dec_now = r_subst(vals, pl["decreases"])
        _entail(s["facts"], dec_now, items)
        if prev_dec is not None:
            _entail(s["facts"], r_sub(r_sub(prev_dec, dec_now), r_const(1)), items)

    def abstract_place(first, pl):
        regs = {r: first["reg"][r] for r in pl["keep"]}
        for r, vid in pl["loop_vars"]:
            regs[r] = r_var(vid)
        base = [
            r_sub(r_var(0), r_const(spec_stack)),
            r_sub(r_const(M64 - 1), r_var(0)),
            r_var(1),
        ]
        if spec_max_stdin is not None:
            base.append(r_sub(r_const(spec_max_stdin), r_var(1)))
        lv_facts = []
        for _, vid in pl["loop_vars"]:
            lv_facts.extend([r_var(vid), r_sub(r_const(M64 - 1), r_var(vid))])
        return {
            "reg": regs,
            "byte_reg": {},
            "nvars": pl["nvars"],
            "facts": list(pl["facts"]) + lv_facts + base,
            "zf": ("unknown",),
            "cf": ("unknown",),
            "sp_off": pl["sp_off"],
            "failed": pl["failed"],
            "stdin_pos": pl["stdin_pos"],
            "stdin_eof": pl["stdin_eof"],
            "stdout_run": pl.get("stdout_run"),
            "spans": list(pl["spans"]),
        }

    def step_call(s, c):
        sub, sub_w, outs, reads, all_b = {}, {}, [], [], {}
        reg_of = {nm: r for (nm, _, _), r in zip(c["args"], c["arg_regs"])}
        for (nm, kind, extra), r in zip(c["args"], c["arg_regs"]):
            if kind == "out":
                off = r_sp_off(s["reg"][r])
                outs.append((nm, off, extra))
                all_b[nm] = (off, r_const(extra))
            elif kind == "bytes":
                off = r_sp_off(s["reg"][r])
                lrow = s["reg"][reg_of[extra]]
                _entail(s["facts"], lrow, items)
                _entail(s["facts"], r_sub(r_const(-off), lrow), items)
                exact_zero = any(
                    sp[0] == "stdinSlice" and sp[1] == off and sp[2] == r_const(0) and sp[3] == lrow
                    for sp in s["spans"]
                )
                if exact_zero:
                    _entail_eq(s["facts"], lrow, r_var(1), items)
                    arg_ex = "(name stdin)"
                else:
                    found = next(((sp[2], sp[3]) for sp in s["spans"] if sp[0] == "stdinSlice" and sp[1] == off), None)
                    if found is None:
                        raise RuntimeError(f"exec-prover: missing stdinSlice at off {off} for slice `{nm}`")
                    st_r, ln_r = found
                    _entail_eq(s["facts"], ln_r, lrow, items)
                    _entail(s["facts"], st_r, items)
                    hi_r = r_add(st_r, lrow)
                    _entail(s["facts"], r_sub(r_var(1), hi_r), items)
                    arg_ex = f"(slice (name stdin) {_row_to_sexpr_str(st_r)} {_row_to_sexpr_str(hi_r)})"
                sub[nm] = arg_ex
                sub_w[nm] = arg_ex
                reads.append((off, lrow))
                all_b[nm] = (off, lrow)
            elif kind == "bytesConst":
                off = r_sp_off(s["reg"][r])
                sp_ex = next((sp[3] for sp in s["spans"] if sp[0] == "specBytes" and sp[1] == off and sp[2] == extra), None)
                if sp_ex is not None:
                    ex = sp_ex
                else:
                    found = next(((sp[2], sp[3]) for sp in s["spans"] if sp[0] == "stdinSlice" and sp[1] == off), None)
                    if found is None:
                        raise RuntimeError(f"exec-prover: missing span at off {off} for fixed arg `{nm}`")
                    st_r, ln_r = found
                    _entail(s["facts"], st_r, items)
                    _entail(s["facts"], r_sub(ln_r, r_const(extra)), items)
                    hi_r = r_add(st_r, r_const(extra))
                    _entail(s["facts"], r_sub(r_var(1), hi_r), items)
                    ex = f"(slice (name stdin) {_row_to_sexpr_str(st_r)} {_row_to_sexpr_str(hi_r)})"
                sub[nm] = ex
                sub_w[nm] = ex
                reads.append((off, r_const(extra)))
                all_b[nm] = (off, r_const(extra))
            elif kind == "fixed":
                off = r_sp_off(s["reg"][r])
                ex = next(sp[3] for sp in s["spans"] if sp[0] == "specBytes" and sp[1] == off and sp[2] == extra)
                sub_w[nm] = ex
                reads.append((off, r_const(extra)))
                all_b[nm] = (off, r_const(extra))
            elif kind == "number":
                rv = s["reg"][r]
                _entail(s["facts"], rv, items)
                _entail(s["facts"], r_sub(r_const(M64 - 1), rv), items)
                for bx, bd in c["bounds"]:
                    if bx == nm:
                        _entail(s["facts"], r_sub(r_const(bd - 1), rv), items)
                rx = _row_to_sexpr_str(rv)
                sub[nm] = rx
                sub_w[nm] = rx
        outs.reverse()
        reads.reverse()
        for _, oo, on in outs:
            for ro, rlen in reads:
                if oo + on > ro:
                    _entail(s["facts"], r_sub(r_const(oo - ro), rlen), items)
        for x, y, _ in c["disjoint"]:
            ox, lx = all_b[x]
            oy, ly = all_b[y]
            if ox <= oy:
                _entail(s["facts"], r_sub(r_const(oy - ox), lx), items)
            else:
                _entail(s["facts"], r_sub(r_const(ox - oy), ly), items)
        out_nm, out_off, out_sz = outs[0]
        if c["ensures"]:
            val_str = c["ensures"][0][3]
            val_node = statement.parse_forms(val_str)[0]
            direct_id = None
            if (isinstance(val_node, list) and len(val_node) == 3 and val_node[0] == "call"
                    and isinstance(val_node[2], list) and len(val_node[2]) == 2 and val_node[2][0] == "name"):
                g, src_nm = val_node[1], val_node[2][1]
                if (_is_identity_byte_def(defs, g, out_sz)
                        and any(an == src_nm and ak == "bytesConst" and ae == out_sz for an, ak, ae in c["args"])
                        and src_nm in sub):
                    direct_id = sub[src_nm]
            ex_new = direct_id if direct_id is not None else _subst_simple_sexpr(sub, val_str)
        else:
            ex_new = _subst_simple_sexpr(sub_w, c["ensuresW"][0][2])
        kept = [
            sp for sp in s["spans"]
            if sp[1] >= s["sp_off"] and (
                (sp[0] == "specBytes" and (sp[1] + sp[2] <= out_off or out_off + out_sz <= sp[1]))
                or (sp[0] == "stdinSlice" and out_off + out_sz <= sp[1])
            )
        ]
        s2 = copy_sym(s)
        s2["reg"] = {r: v for r, v in s["reg"].items() if r == RSP or r in c["keeps"]}
        s2["byte_reg"] = {}
        s2["zf"] = ("unknown",)
        s2["cf"] = ("unknown",)
        s2["spans"] = [("specBytes", out_off, out_sz, ex_new)] + kept
        return s2

    def step_sys(s):
        nr = r_as_const(s["reg"][_sys_nr_reg(arm)])
        if nr == _sys_exit_nr(arm):
            cr = s["reg"][_sys_arg0(arm)]
            if s["failed"]:
                _entail(s["facts"], r_sub(cr, r_const(1)), items)
                _entail(s["facts"], r_sub(r_const(255), cr), items)
            else:
                _entail_eq(s["facts"], cr, r_const(0), items)
                _entail_eq(s["facts"], s["stdin_pos"], r_var(1), items)
                _, sz, sent = s["stdout_run"]
                _entail_eq(s["facts"], sent, r_const(sz), items)
            return []
        if nr == _sys_read_nr(arm):
            rel = r_sp_base(s["reg"][_sys_arg1(arm)])
            lrow = s["reg"][_sys_arg2(arm)]
            _entail(s["facts"], r_add(rel, r_const(spec_stack)), items)
            _entail(s["facts"], r_sub(lrow, r_const(1)), items)
            _entail(s["facts"], r_sub(r_const(0), r_add(rel, lrow)), items)
            prev = next(
                (sp for sp in s["spans"] if sp[0] == "stdinSlice"
                 and rel == r_add(r_const(sp[1]), sp[3]) and r_add(sp[2], sp[3]) == s["stdin_pos"]),
                None,
            )
            kept_specs = []
            for sp in s["spans"]:
                if sp[0] == "specBytes":
                    _entail(s["facts"], r_sub(rel, r_const(sp[1] + sp[2])), items)
                    kept_specs.append(sp)
            s_eof = copy_sym(s)
            s_eof["facts"] = [r_sub(r_var(1), s["stdin_pos"]), r_sub(s["stdin_pos"], r_var(1))] + s_eof["facts"]
            s_eof["stdin_eof"] = True
            s_eof = after_sys(s_eof, r_const(0))

            kv = r_var(s["nvars"])
            s_rd = copy_sym(s)
            s_rd["nvars"] = s["nvars"] + 1
            s_rd["facts"] = [
                r_sub(kv, r_const(1)),
                r_sub(lrow, kv),
                r_sub(r_sub(r_var(1), s["stdin_pos"]), kv),
            ] + s_rd["facts"]
            s_rd["stdin_pos"] = r_add(s["stdin_pos"], kv)
            if prev is not None:
                head_spans = [("stdinSlice", prev[1], prev[2], r_add(prev[3], kv))]
            else:
                off = r_as_const(rel)
                head_spans = [("stdinSlice", off, s["stdin_pos"], kv)] if off is not None else []
            s_rd["spans"] = head_spans + kept_specs
            s_rd = after_sys(s_rd, kv)

            ev = r_var(s["nvars"])
            s_err = copy_sym(s)
            s_err["nvars"] = s["nvars"] + 1
            s_err["facts"] = [
                r_sub(ev, r_const(M64 - 4095)),
                r_sub(r_const(M64 - 1), ev),
            ] + s_err["facts"]
            s_err["failed"] = True
            s_err["spans"] = []
            s_err = after_sys(s_err, ev)
            return [s_eof, s_rd, s_err]
        if nr == _sys_write_nr(arm):
            rel = r_sp_base(s["reg"][_sys_arg1(arm)])
            lrow = s["reg"][_sys_arg2(arm)]
            _entail(s["facts"], r_add(rel, r_const(spec_stack)), items)
            _entail(s["facts"], r_sub(lrow, r_const(1)), items)
            _entail(s["facts"], r_sub(r_const(0), r_add(rel, lrow)), items)
            sent = r_const(0) if s["stdout_run"] is None else s["stdout_run"][2]
            mat = next(
                (sp for sp in s["spans"] if sp[0] == "specBytes"
                 and (s["stdout_run"] is None or (s["stdout_run"][0] == sp[3] and s["stdout_run"][1] == sp[2]))
                 and rel == r_add(r_const(sp[1]), sent)),
                None,
            )
            _, _, sz, ex = mat
            _entail(s["facts"], sent, items)
            _entail(s["facts"], r_sub(r_const(sz), r_add(sent, lrow)), items)
            kv = r_var(s["nvars"])
            s_wr = copy_sym(s)
            s_wr["nvars"] = s["nvars"] + 1
            s_wr["facts"] = [r_sub(kv, r_const(1)), r_sub(lrow, kv)] + s_wr["facts"]
            s_wr["stdout_run"] = (ex, sz, r_add(sent, kv))
            s_wr = after_sys(s_wr, kv)

            ev = r_var(s["nvars"])
            s_err = copy_sym(s)
            s_err["nvars"] = s["nvars"] + 1
            s_err["facts"] = [r_sub(ev, r_const(M64 - 4095)), r_sub(r_const(M64 - 1), ev)] + s_err["facts"]
            s_err["failed"] = True
            s_err = after_sys(s_err, ev)
            return [s_wr, s_err]
        raise RuntimeError(f"exec-prover: forbidden syscall {nr}")

    def explore_cases(active, s, pc, cases):
        for extra in cases:
            dead = _derive_refute(s["facts"], extra)
            if dead is not None:
                items.append(("qdead", dead[0], dead[1]))
            else:
                items.append("elive")
                s2 = copy_sym(s)
                s2["facts"] = list(extra) + s2["facts"]
                explore(active, s2, pc)

    def explore_instr(active, s, pc):
        nxt, eff, bind = code[pc]
        if len(eff) == 1 and eff[0][0] == "syscall":
            for b in step_sys(s):
                explore(active, b, nxt)
            return
        if len(eff) == 1 and eff[0][0] == "call":
            tgt = bind[eff[0][1]]
            s2 = step_call(s, callees[tgt])
            explore(active, s2, nxt)
            return
        if len(eff) == 1 and eff[0][0] == "jump":
            tpc = int(bind[eff[0][1]], 0)
            cond = eff[0][2]
            if cond is None:
                explore(active, s, tpc)
                return
            flag, want = cond
            if flag == "zf":
                _, a, b = s["zf"]
                base = ([[r_sub(a, b), r_sub(b, a)]], [[r_sub(r_sub(b, a), r_const(1))], [r_sub(r_sub(a, b), r_const(1))]])
            elif flag == "cf":
                _, a, b = s["cf"]
                base = ([[r_sub(r_sub(b, a), r_const(1))]], [[r_sub(a, b)]])
            elif flag == "hi":
                _, a, b = s["zf"]
                base = ([[r_sub(r_sub(a, b), r_const(1))]], [[r_sub(b, a)]])
            else:
                raise RuntimeError(f"exec-prover: unknown flag `{flag}`")
            t_cases, f_cases = base if want else (base[1], base[0])
            explore_cases(active, s, tpc, t_cases)
            explore_cases(active, s, nxt, f_cases)
            return
        s2 = copy_sym(s)
        for st in eff:
            _, dst, rhs = st
            if rhs[0] == "call" and rhs[1] == "mem8":
                base_e, disp_e = rhs[2]
                bv, _ = step_val(bind, s2, base_e)
                off = r_sp_off(bv) + eval_num(bind, disp_e)
                found = next((sp for sp in s2["spans"] if sp[0] == "stdinSlice" and sp[1] <= off), None)
                if found is None:
                    raise RuntimeError(f"exec-prover: mem8 load at off {off} has no covering stdinSlice")
                _, s_off, st_r, ln_r = found
                _entail(s2["facts"], r_sub(ln_r, r_const(off - s_off + 1)), items)
                dst_r = _reg_idx(arm, bind.get(dst, dst))
                s2["reg"].pop(dst_r, None)
                s2["byte_reg"][dst_r] = r_add(st_r, r_const(off - s_off))
                continue
            if dst.startswith("mem8(") and rhs[0] == "call" and rhs[1] == "low8":
                lhs_e = _parse_eff_expr(dst)
                base_e, disp_e = lhs_e[2]
                src_nm = rhs[2][0][1]
                src_r = _reg_idx(arm, bind.get(src_nm, src_nm))
                idx_r = s2["byte_reg"][src_r]
                bv, _ = step_val(bind, s2, base_e)
                off = r_sp_off(bv) + eval_num(bind, disp_e)
                kept = [
                    sp for sp in s2["spans"]
                    if sp[0] == "specBytes" and s2["sp_off"] <= sp[1]
                    and (sp[1] + sp[2] <= off or off + 1 <= sp[1])
                ]
                s2["spans"] = [("stdinSlice", off, idx_r, r_const(1))] + kept
                continue
            vr, vf = step_val(bind, s2, rhs)
            if dst == "zf":
                s2["zf"] = vf
            elif dst == "cf":
                s2["cf"] = vf
            else:
                r = _reg_idx(arm, bind.get(dst, dst))
                s2["byte_reg"].pop(r, None)
                if r == RSP:
                    s2["reg"][RSP] = vr
                    s2["sp_off"] = r_sp_off(vr)
                elif vr is not None:
                    s2["reg"][r] = vr
                else:
                    s2["reg"].pop(r, None)
        explore(active, s2, nxt)

    dirs = dict(directives_by_pc or {})

    def run_directive(active, s, pc, spec):
        kind = spec[0]
        if kind == "fold":
            _, off, def_name, br, peel, tgt_str, let_w = spec
            s2 = _apply_fold(defs, s, pc, off, def_name, br, peel, tgt_str, let_w, items)
            explore(active, s2, pc, skip_dir=True)
        elif kind == "split_fold":
            _, split_row, pos_spec, neg_spec = spec
            items.append(("esplit", pc, split_row))
            s_pos = copy_sym(s)
            s_pos["facts"] = [split_row] + s_pos["facts"]
            run_directive(active, s_pos, pc, pos_spec)
            s_neg = copy_sym(s)
            s_neg["facts"] = [r_neg(split_row)] + s_neg["facts"]
            run_directive(active, s_neg, pc, neg_spec)
        else:
            raise RuntimeError(f"exec-prover: unknown directive `{spec}`")

    def explore(active, s, pc, skip_dir=False):
        if not skip_dir and pc in dirs:
            run_directive(active, s, pc, dirs[pc])
            return
        if active is not None and active[0] == pc:
            _, first, pl = active
            check_arrival(first, pl, s, pl["decreases"])
            return
        if pc in places:
            pl = places[pc]
            check_arrival(s, pl, s, None)
            abs_s = abstract_place(s, pl)
            explore_instr((pc, s, pl), abs_s, pc)
            return
        explore_instr(active, s, pc)

    entry_facts = [
        r_sub(r_var(0), r_const(spec_stack)),
        r_sub(r_const(M64 - 1), r_var(0)),
        r_var(1),
    ]
    if spec_max_stdin is not None:
        entry_facts.append(r_sub(r_const(spec_max_stdin), r_var(1)))
    entry_s = {
        "reg": {RSP: r_var(0)},
        "byte_reg": {},
        "nvars": 2,
        "facts": entry_facts,
        "zf": ("unknown",),
        "cf": ("unknown",),
        "sp_off": 0,
        "failed": False,
        "stdin_pos": r_const(0),
        "stdin_eof": False,
        "stdout_run": None,
        "spans": [],
    }
    explore(None, entry_s, 0)

    out = ["for _start"]
    row_dict = {}

    def intern_row(r, dst):
        rs = r_fmt(r)
        rid = row_dict.get(rs)
        if rid is None:
            rid = len(row_dict)
            row_dict[rs] = rid
            dst.append("d " + rs)
        return rid

    for pc in sorted(places):
        out.extend(_format_eplace(arm, places[pc], intern_row))
    for it in items:
        if isinstance(it, str):
            out.append(it)
        elif it[0] in ("q", "qdead"):
            tag, starts, steps = it
            rids = [intern_row(r, out) for r in starts]
            out.append(statement.format_q_record(rids, steps, tag=tag))
        elif it[0] == "esplit":
            _, spc, srow = it
            rid = intern_row(srow, out)
            out.append(f"esplit {spc} {rid}")
        elif it[0] == "efold":
            _, fpc, foff, fnm, fbr, fpeel, ftgt, fw = it
            rid = intern_row(fw, out)
            out.append(f"efold {fpc} {foff} {fnm} {fbr} {fpeel} {ftgt} | {rid}")
        else:
            raise RuntimeError(f"exec-prover: unexpected item {it!r}")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------
# Bob's Static Linux `b3stdin` `_start` Builder (x86-64 and AArch64)
# ---------------------------------------------------------------------------

# The contracts of the two programs, for at most 1,024 bytes of input and for input of any length.
PROGRAMS = {
    ('x86-64', False): '7daaxl64fhcltdv65zwbkjimhuhtdamudz7sjcpkab5w345m2cqa',
    ('arm64', False): '2w3kiu5tplzs6jgtfciw3zg5hffoywkr6kvjwb7bwvsc4pttztba',
    ('x86-64', True): 'rwiwx4qhytudt75qogojthgvjrmph4yhpmirwpgjlnvwd32sn5ua',
    ('arm64', True): 'yxbgrexthktjf26hftertdnm2tl7d57ob6gbmjabcv675g3brb6a',
}
# Definitions in these texts: the line that the program writes, the hash of its input, and, for input of any
# length, the state after so many whole blocks.
_LINE, _HASH, _STATE = "f0", "f3", "f20"

def build_b3stdin_start(target, b3_sym="blake3_one_chunk", hex_sym="hex64_nl"):
    """Assemble Bob's standalone zero-libc Linux `_start` for `b3stdin` (<= 1024 B Slice 1).

    Returns `(start_o_bytes, places_by_pc)`.
    """
    out_sexpr = f"(call {_LINE} (call bytes_of (call {_HASH} (name stdin))))"
    if target == "x86-64":
        lines = [
            "sub rsp, 1152",
            "mov rbx, 0",
            ".Lread_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            "mov rsi, rsp",
            "add rsi, rbx",
            "mov rdx, 1025",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lread_done",
            "cmp rax, 1025",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lread_loop",
            ".Lread_done:",
            "lea rdi, [rsp + 1040]",
            "mov rsi, rsp",
            "mov rdx, rbx",
            f"call {b3_sym}",
            "lea rdi, [rsp + 1072]",
            "lea rsi, [rsp + 1040]",
            f"call {hex_sym}",
            "mov rbx, 0",
            ".Lwrite_loop:",
            "cmp rbx, 65",
            "je .Lwrite_done",
            "mov rax, 1",
            "mov rdi, 1",
            "lea rsi, [rsp + 1072]",
            "add rsi, rbx",
            "mov rdx, 65",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 65",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lwrite_loop",
            ".Lwrite_done:",
            "mov rax, 231",
            "mov rdi, 0",
            "syscall",
            ".Lio_err:",
            "mov rax, 231",
            "mov rdi, 1",
            "syscall",
        ]
        where = {}
        o_bytes = x86_asm.build_elf("_start", "_start", lines, [], [], where=where)
        read_pc = where[".Lread_loop"]
        write_pc = where[".Lwrite_loop"]
        loop_reg = _reg_idx(False, "rbx")
    elif target == "arm64":
        lines = [
            "sub sp, sp, #1152",
            "mov x19, #0",
            ".Lread_loop:",
            "mov x8, #63",
            "mov x0, #0",
            "add x1, sp, #0",
            "add x1, x1, x19",
            "mov x2, #1025",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lread_done",
            "cmp x0, #1025",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lread_loop",
            ".Lread_done:",
            "add x0, sp, #1040",
            "add x1, sp, #0",
            "mov x2, x19",
            f"bl {b3_sym}",
            "add x0, sp, #1072",
            "add x1, sp, #1040",
            f"bl {hex_sym}",
            "mov x19, #0",
            ".Lwrite_loop:",
            "cmp x19, #65",
            "b.eq .Lwrite_done",
            "mov x8, #64",
            "mov x0, #1",
            "add x1, sp, #1072",
            "add x1, x1, x19",
            "mov x2, #65",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #65",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lwrite_loop",
            ".Lwrite_done:",
            "mov x8, #94",
            "mov x0, #0",
            "svc #0",
            ".Lio_err:",
            "mov x8, #94",
            "mov x0, #1",
            "svc #0",
        ]
        where = {}
        o_bytes = arm64_asm.build_elf("_start", "_start", lines, [], [], where=where)
        read_pc = where[".Lread_loop"]
        write_pc = where[".Lwrite_loop"]
        loop_reg = _reg_idx(True, "x19")
    else:
        raise ValueError(f"unsupported target `{target}`")

    places_by_pc = {
        read_pc: {
            "pc": read_pc,
            "nvars": 3,
            "sp_off": -1152,
            "failed": False,
            "stdin_eof": False,
            "keep": [RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [r_sub(r_var(1), r_var(2))],
            "stdin_pos": r_var(2),
            "stdout_run": None,
            "spans": [("stdinSlice", -1152, r_const(0), r_var(2))],
            "decreases": r_sub(r_var(1), r_var(2)),
        },
        write_pc: {
            "pc": write_pc,
            "nvars": 3,
            "sp_off": -1152,
            "failed": False,
            "stdin_eof": True,
            "keep": [RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [r_sub(r_const(65), r_var(2))],
            "stdin_pos": r_var(1),
            "stdout_run": (out_sexpr, 65, r_var(2)),
            "spans": [("specBytes", -80, 65, out_sexpr)],
            "decreases": r_sub(r_const(65), r_var(2)),
        },
    }
    return o_bytes, places_by_pc


# ---------------------------------------------------------------------------
# Bob's Streaming Static Linux `b3stdin` `_start` Builder (<= 2^64 - 1 B = 16 EB)
# ---------------------------------------------------------------------------

STREAM_B3_SYMS = (
    "b3_init",
    "b3_copy_st",
    "b3_compute_carried_cv",
    "b3_store_cv",
    "b3_finalize",
)


def build_b3stdin_stream_start(target, syms=None, hex_sym="hex64_nl"):
    """Assemble Bob's standalone zero-libc streaming Linux `_start` for `b3stdin`
    (arbitrary finite `stdin.len <= 2^64 - 1` B = 16 exabytes in a constant 5,152 B stack frame).

    Returns `(start_o_bytes, places_by_pc, directives_by_pc)`.
    """
    sm = dict(zip(STREAM_B3_SYMS, STREAM_B3_SYMS))
    if syms:
        sm.update(syms)
    out_sexpr = f"(call {_LINE} (call bytes_of (call {_HASH} (name stdin))))"
    if target == "x86-64":
        lines = [
            "sub rsp, 5152",
            "lea rdi, [rsp + 32]",
            f"call {sm['b3_init']}",
            ".Lafter_init:",
            "mov r12, 0",
            "mov rbx, 0",
            ".Lread_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            "lea rsi, [rsp + 3488]",
            "add rsi, rbx",
            "mov rdx, 1025",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lread_done",
            "cmp rax, 1025",
            "ja .Lio_err",
            "add rbx, rax",
            "cmp rbx, 1025",
            "je .Lflush_chunk",
            "jmp .Lread_loop",
            ".Lflush_chunk:",
            "lea rdi, [rsp + 1760]",
            "lea rsi, [rsp + 32]",
            f"call {sm['b3_copy_st']}",
            "mov rdi, rsp",
            "lea rsi, [rsp + 32]",
            "lea rdx, [rsp + 3488]",
            "mov rcx, r12",
            f"call {sm['b3_compute_carried_cv']}",
            "lea rdi, [rsp + 32]",
            "lea rsi, [rsp + 1760]",
            "mov rdx, rsp",
            "mov rcx, r12",
            f"call {sm['b3_store_cv']}",
            "movzx eax, byte ptr [rsp + 4512]",
            "mov byte ptr [rsp + 3488], al",
            "add r12, 1",
            "mov rbx, 1",
            ".Lfold_flush:",
            "jmp .Lread_loop",
            ".Lread_done:",
            "lea rdi, [rsp + 4544]",
            "lea rsi, [rsp + 32]",
            "lea rdx, [rsp + 3488]",
            "mov rcx, rbx",
            "mov r8, r12",
            f"call {sm['b3_finalize']}",
            ".Lafter_fin:",
            "lea rdi, [rsp + 4576]",
            "lea rsi, [rsp + 4544]",
            f"call {hex_sym}",
            "mov rbx, 0",
            ".Lwrite_loop:",
            "cmp rbx, 65",
            "je .Lwrite_done",
            "mov rax, 1",
            "mov rdi, 1",
            "lea rsi, [rsp + 4576]",
            "add rsi, rbx",
            "mov rdx, 65",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 65",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lwrite_loop",
            ".Lwrite_done:",
            "mov rax, 231",
            "mov rdi, 0",
            "syscall",
            ".Lio_err:",
            "mov rax, 231",
            "mov rdi, 1",
            "syscall",
        ]
        where = {}
        o_bytes = x86_asm.build_elf("_start", "_start", lines, [], [], where=where)
        n_reg = _reg_idx(False, "r12")
        got_reg = _reg_idx(False, "rbx")
    elif target == "arm64":
        lines = [
            "sub sp, sp, #2576",
            "sub sp, sp, #2576",
            "add x0, sp, #32",
            f"bl {sm['b3_init']}",
            ".Lafter_init:",
            "mov x20, #0",
            "mov x19, #0",
            ".Lread_loop:",
            "mov x8, #63",
            "mov x0, #0",
            "add x1, sp, #3488",
            "add x1, x1, x19",
            "mov x2, #1025",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lread_done",
            "cmp x0, #1025",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "cmp x19, #1025",
            "b.eq .Lflush_chunk",
            "b .Lread_loop",
            ".Lflush_chunk:",
            "add x0, sp, #1760",
            "add x1, sp, #32",
            f"bl {sm['b3_copy_st']}",
            "add x0, sp, #0",
            "add x1, sp, #32",
            "add x2, sp, #3488",
            "mov x3, x20",
            f"bl {sm['b3_compute_carried_cv']}",
            "add x0, sp, #32",
            "add x1, sp, #1760",
            "add x2, sp, #0",
            "mov x3, x20",
            f"bl {sm['b3_store_cv']}",
            "add x1, sp, #3488",
            "ldrb w9, [x1, #1024]",
            "strb w9, [x1, #0]",
            "add x20, x20, #1",
            "mov x19, #1",
            ".Lfold_flush:",
            "b .Lread_loop",
            ".Lread_done:",
            "add x0, sp, #3488",
            "add x0, x0, #1056",
            "add x1, sp, #32",
            "add x2, sp, #3488",
            "mov x3, x19",
            "mov x4, x20",
            f"bl {sm['b3_finalize']}",
            ".Lafter_fin:",
            "add x0, sp, #3488",
            "add x0, x0, #1088",
            "add x1, sp, #3488",
            "add x1, x1, #1056",
            f"bl {hex_sym}",
            "mov x19, #0",
            ".Lwrite_loop:",
            "cmp x19, #65",
            "b.eq .Lwrite_done",
            "mov x8, #64",
            "mov x0, #1",
            "add x1, sp, #3488",
            "add x1, x1, #1088",
            "add x1, x1, x19",
            "mov x2, #65",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #65",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lwrite_loop",
            ".Lwrite_done:",
            "mov x8, #94",
            "mov x0, #0",
            "svc #0",
            ".Lio_err:",
            "mov x8, #94",
            "mov x0, #1",
            "svc #0",
        ]
        where = {}
        o_bytes = arm64_asm.build_elf("_start", "_start", lines, [], [], where=where)
        n_reg = _reg_idx(True, "x20")
        got_reg = _reg_idx(True, "x19")
    else:
        raise ValueError(f"unsupported target `{target}`")

    read_pc = where[".Lread_loop"]
    write_pc = where[".Lwrite_loop"]
    pos_row = r_add(r_scale(1024, r_var(2)), r_var(3))
    places_by_pc = {
        read_pc: {
            "pc": read_pc,
            "nvars": 4,
            "sp_off": -5152,
            "failed": False,
            "stdin_eof": False,
            "keep": [RSP],
            "loop_vars": [(n_reg, 2), (got_reg, 3)],
            "facts": [
                r_sub(r_const(1024), r_var(3)),
                r_sub(r_var(1), pos_row),
                r_sub(r_scale(1 << 54, r_var(3)), r_var(2)),
            ],
            "stdin_pos": pos_row,
            "stdout_run": None,
            "spans": [
                ("specBytes", -5120, 1728, f"(call {_STATE} (name stdin) (name _v2))"),
                ("stdinSlice", -1664, r_scale(1024, r_var(2)), r_var(3)),
            ],
            "decreases": r_sub(r_var(1), pos_row),
        },
        write_pc: {
            "pc": write_pc,
            "nvars": 3,
            "sp_off": -5152,
            "failed": False,
            "stdin_eof": True,
            "keep": [RSP],
            "loop_vars": [(got_reg, 2)],
            "facts": [r_sub(r_const(65), r_var(2))],
            "stdin_pos": r_var(1),
            "stdout_run": (out_sexpr, 65, r_var(2)),
            "spans": [("specBytes", -576, 65, out_sexpr)],
            "decreases": r_sub(r_const(65), r_var(2)),
        },
    }
    directives_by_pc = {
        where[".Lafter_init"]: (
            "fold", -5120, _STATE, True, False,
            f"(call {_STATE} (name stdin) (num 0))", None,
        ),
        where[".Lfold_flush"]: (
            "fold", -5120, _STATE, False, False,
            f"(call {_STATE} (name stdin) (bin + (name _v2) (num 1)))", None,
        ),
        where[".Lafter_fin"]: (
            "split_fold",
            r_sub(r_var(2), r_const(1)),
            (
                "fold", -608, _HASH, False, True,
                f"(call bytes_of (call {_HASH} (name stdin)))", r_var(2),
            ),
            (
                "fold", -608, _HASH, True, True,
                f"(call bytes_of (call {_HASH} (name stdin)))", None,
            ),
        ),
    }
    return o_bytes, places_by_pc, directives_by_pc


# Bob's imports. The preset chooses call targets by contract, not by a
# supplier's function names, source filenames or order of delivery.
_ONE = {
    'x86-64': 'nnhclfcn5m6dtckeflxe6wix4nlspdaiydcbhn2z6lmaiv6omjca',
    'arm64': 'e4wedop5qwifp5sci5trh3zfkcfjxmzc67m4jjwmqgwcphuw3mcq',
}
_STREAM = {
    'b3_init': 'lufcnxyx5lhqdifzl3z4f34ytzewk233leiftmg4fsyqduri3dfq',
    'b3_copy_st': 'rh2ir5v25xm2pbgk3paqlgarpi42mzfbef6pa3pa5rzhlkpkhdpa',
    'b3_store_cv': 'tpeyrosoyrceux6iuamgoxlwuswqiop2tx5ef4p622egoc2neyoq',
}
_CARRY = {
    'x86-64': 'afukx25v2gskbguygjrb5ft5bb6bx3ujd377q2a4oiym3c6yo2cq',
    'arm64': 'xmoridqda4fwnoipvjxvg2a4qyisn5hv2xj5jv6zu4gtapn6ve5a',
}
_FINAL = {
    'x86-64': 'pyzvjqjhpmg5skcdzknbn2ace4kx3akxznpum56bj2x47y5vsmcq',
    'arm64': 'fqyubvjga6anviydrnqavzpur4fnglja4v4i7sd2ggmwrkn5jy6a',
}


def runner(target, needs, order, stream, hex_obj):
    """Bob's half only, from the contracts: `_start`, which calls his own hex encoder and the functions of the library."""
    if (cid := ode_canon.contract_id(order)) != PROGRAMS[target, stream]:
        raise ValueError(f'this preset makes a program for the contract {PROGRAMS[target, stream]}, and not for {cid}')
    if stream:
        roles = dict(_STREAM, b3_compute_carried_cv=_CARRY[target], b3_finalize=_FINAL[target])
    else:
        roles = {'blake3_one_chunk': _ONE[target]}
    calls = {role:ode_canon.accord_symbol(cid) for role,cid in roles.items()}
    if set(calls.values()) != set(needs):
        raise ValueError('selected library contracts differ from this runner’s imports')
    formatter = symbol_of(hex_obj)
    made = build_b3stdin_stream_start(target, calls, formatter) if stream else build_b3stdin_start(target, calls['blake3_one_chunk'], formatter)
    return proved(target, order, dict(needs) | {formatter: contract_of(hex_obj)}, *made)


def _arm64_load_imm(reg, val):
    """Load exact constant `0 <= val < 2^32` into `reg` using only `arm64/arm64.tab` instructions."""
    if val < 0 or val >= (1 << 32):
        raise ValueError(f"arm64 filter immediate out of range: {val}")
    if val <= 65535:
        return [f"mov {reg}, #{val}"]
    steps = []
    cur = val
    while cur > 65535:
        rem = cur & 0xFFF
        cur >>= 12
        steps.append((12, rem))
    lines = [f"mov {reg}, #{cur}"]
    for bits, rem in reversed(steps):
        lines.extend([f"add {reg}, {reg}, {reg}"] * bits)
        if rem:
            lines.append(f"add {reg}, {reg}, #{rem}")
    return lines


def _arm64_sub_sp(frame):
    """Emit 16-byte-aligned `sub sp, sp, #...` sequence for any positive multiple of 16."""
    if frame <= 0 or frame % 16 != 0:
        raise ValueError(f"arm64 stack frame must be a positive multiple of 16, got {frame}")
    q, rem = divmod(frame, 4080)
    lines = ["sub sp, sp, #4080"] * q
    if rem:
        lines.append(f"sub sp, sp, #{rem}")
    return lines


def _arm64_add_sp(dst, off):
    """Compute `dst = sp + off` for any non-negative offset `off`."""
    if off < 0:
        raise ValueError(f"negative stack offset: {off}")
    if off <= 4095:
        return [f"add {dst}, sp, #{off}"]
    q, rem = divmod(off, 4080)
    lines = [f"add {dst}, sp, #4080"] + [f"add {dst}, {dst}, #4080"] * (q - 1)
    if rem:
        lines.append(f"add {dst}, {dst}, #{rem}")
    return lines


def _expr_to_sexpr(expr_text):
    """Lower a pure Accord expression (e.g. `f0(stdin)`) to canonical verifier S-expression text."""
    from ode2_parse import Parser, IdentExpr, IntLit, CallExpr, BinExpr, IndexExpr
    node = Parser(expr_text, "<exec-rhs>").parse_expr()

    def _emit(e):
        if isinstance(e, IdentExpr):
            return f"(name {e.name})"
        if isinstance(e, IntLit):
            return f"(num {e.value})"
        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
            if not e.args:
                return f"(call {e.callee.name})"
            return f"(call {e.callee.name} " + " ".join(_emit(a) for a in e.args) + ")"
        if isinstance(e, BinExpr):
            return f"(bin {e.op} {_emit(e.lhs)} {_emit(e.rhs)})"
        if isinstance(e, IndexExpr):
            return f"(index {_emit(e.base)} {_emit(e.idx)})"
        raise ValueError(f"filter runner: unsupported `ensures stdout == ...` expression `{expr_text}`")

    return _emit(node)


def build_filter_start(target, callee_sym, max_stdin, out_len, out_sexpr):
    """Assemble and annotate a zero-libc Linux `_start` buffered stdin-to-stdout filter calling
    one C-ABI library function `f(out out: [out_len]u8, inp: []u8)` with `inp.len <= max_stdin`."""
    if max_stdin < 0 or max_stdin >= (1 << 30):
        raise ValueError(f"filter runner: max_stdin out of range: {max_stdin}")
    if out_len <= 0 or out_len >= (1 << 24):
        raise ValueError(f"filter runner: out_len out of range: {out_len}")
    out_off = 0
    inp_off = ((out_len + 15) // 16) * 16
    read_lim = max_stdin + 1
    frame = ((inp_off + read_lim + 15) // 16) * 16

    if target == "x86-64":
        lines = [
            f"sub rsp, {frame}",
            "mov rbx, 0",
            ".Lread_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            f"lea rsi, [rsp + {inp_off}]",
            "add rsi, rbx",
            f"mov rdx, {read_lim}",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lread_done",
            f"cmp rax, {read_lim}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lread_loop",
            ".Lread_done:",
            f"cmp rbx, {read_lim}",
            "jae .Lio_err",
            "mov rdi, rsp",
            f"lea rsi, [rsp + {inp_off}]",
            "mov rdx, rbx",
            f"call {callee_sym}",
            "mov rbx, 0",
            ".Lwrite_loop:",
            f"cmp rbx, {out_len}",
            "je .Lwrite_done",
            "mov rax, 1",
            "mov rdi, 1",
            "mov rsi, rsp",
            "add rsi, rbx",
            f"mov rdx, {out_len}",
            "sub rdx, rbx",
            "syscall",
            f"cmp rax, {out_len}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lwrite_loop",
            ".Lwrite_done:",
            "mov rax, 231",
            "mov rdi, 0",
            "syscall",
            ".Lio_err:",
            "mov rax, 231",
            "mov rdi, 1",
            "syscall",
        ]
        where = {}
        o_bytes = x86_asm.build_elf("_start", "_start", lines, [], [], where=where)
        loop_reg = _reg_idx(False, "rbx")
    elif target == "arm64":
        load_lim = _arm64_load_imm("x9", read_lim)
        if out_len <= 4095:
            cmp_out_loop = [f"cmp x19, #{out_len}"]
            load_out_rem = [f"mov x2, #{out_len}", "sub x2, x2, x19"]
            cmp_out_res = [f"cmp x0, #{out_len}"]
        else:
            load_out = _arm64_load_imm("x9", out_len)
            cmp_out_loop = [*load_out, "cmp x19, x9"]
            load_out_rem = [*load_out, "sub x2, x9, x19"]
            cmp_out_res = [*load_out, "cmp x0, x9"]
        lines = [
            *_arm64_sub_sp(frame),
            "mov x19, #0",
            ".Lread_loop:",
            "mov x8, #63",
            "mov x0, #0",
            *_arm64_add_sp("x1", inp_off),
            "add x1, x1, x19",
            *load_lim,
            "sub x2, x9, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lread_done",
            *load_lim,
            "cmp x0, x9",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lread_loop",
            ".Lread_done:",
            *load_lim,
            "cmp x19, x9",
            "b.hs .Lio_err",
            "add x0, sp, #0",
            *_arm64_add_sp("x1", inp_off),
            "mov x2, x19",
            f"bl {callee_sym}",
            "mov x19, #0",
            ".Lwrite_loop:",
            *cmp_out_loop,
            "b.eq .Lwrite_done",
            "mov x8, #64",
            "mov x0, #1",
            "add x1, sp, #0",
            "add x1, x1, x19",
            *load_out_rem,
            "svc #0",
            *cmp_out_res,
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lwrite_loop",
            ".Lwrite_done:",
            "mov x8, #94",
            "mov x0, #0",
            "svc #0",
            ".Lio_err:",
            "mov x8, #94",
            "mov x0, #1",
            "svc #0",
        ]
        where = {}
        o_bytes = arm64_asm.build_elf("_start", "_start", lines, [], [], where=where)
        loop_reg = _reg_idx(True, "x19")
    else:
        raise ValueError(f"unsupported target `{target}`")

    read_pc = where[".Lread_loop"]
    write_pc = where[".Lwrite_loop"]
    places_by_pc = {
        read_pc: {
            "pc": read_pc,
            "nvars": 3,
            "sp_off": -frame,
            "failed": False,
            "stdin_eof": False,
            "keep": [RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [r_sub(r_var(1), r_var(2))],
            "stdin_pos": r_var(2),
            "stdout_run": None,
            "spans": [("stdinSlice", -frame + inp_off, r_const(0), r_var(2))],
            "decreases": r_sub(r_var(1), r_var(2)),
        },
        write_pc: {
            "pc": write_pc,
            "nvars": 3,
            "sp_off": -frame,
            "failed": False,
            "stdin_eof": True,
            "keep": [RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [r_sub(r_const(out_len), r_var(2))],
            "stdin_pos": r_var(1),
            "stdout_run": (out_sexpr, out_len, r_var(2)),
            "spans": [("specBytes", -frame + out_off, out_len, out_sexpr)],
            "decreases": r_sub(r_const(out_len), r_var(2)),
        },
    }
    return o_bytes, places_by_pc, frame


def filter_runner(target, needs, order):
    """A program that reads its input, calls the one function that keeps the contract in `needs`, and writes what that returned."""
    if len(needs) != 1:
        raise ValueError(f"filter preset expects exactly 1 library contract, got {len(needs)}")
    (callee_sym, _), = needs.items()
    stack, max_stdin, rhs = parse_exec_contract_params(order)
    if max_stdin is None:
        raise ValueError("filter preset requires `requires stdin.len <= N` in executable contract")
    cinfo = parse_callee_contracts_from_ocl(target, needs, order)[callee_sym]
    args = cinfo["args"]
    if not (len(args) == 3 and args[0][1] == "out" and args[1][1] == "bytes" and args[2][1] == "number"):
        raise ValueError(
            "filter preset requires library signature `(out out: [K]u8, inp: []u8)`, "
            f"got {args!r}"
        )
    out_len = args[0][2]
    start, places, frame = build_filter_start(target, callee_sym, max_stdin, out_len, _expr_to_sexpr(rhs))
    need_stack = frame + cinfo["stack"] + cinfo["slot"]
    if need_stack > stack:
        raise ValueError(
            f"executable contract stack({stack}) too small for filter frame ({frame}) + callee stack ({cinfo['stack'] + cinfo['slot']})"
        )
    return proved(target, order, needs, start, places)
