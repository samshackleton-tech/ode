#!/usr/bin/env python3
"""statement: what is to be shown of functions, for the verifier in Lean (Core.lean). RELIED ON.

    python3 statement.py SPEC OUT.statement OBJECT:SYMBOL [OBJECT:SYMBOL …]

Each function's instructions as ../kcheck/kdecode.py reads them from its OBJECT's bytes by the table (an
object file for AArch64: as ../arm64/obj.py reads them by ../arm64/arm64.tab, and the function's lines say
`machine arm64`), the contract of each SYMBOL in SPEC and the definitions of SPEC as ../kcheck/ode.py reads
them, written as the lines Main.lean reads. A contract or a definition with anything the verifier in Lean does not read yet is
refused here: no line of a contract is left out. A function is written after those it calls (the verifier
takes a call only by the contract of a function it has shown before). The theorem in SoundTop.lean is about
what these lines say; that they say what the files' bytes and the specification's text say rests on this
file and the two it reads with."""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "kcheck"))
sys.path.insert(0, os.path.join(HERE, "..", "arm64"))
import kdecode, ode
import obj as arm64_obj


def arm64(path):
    """Is the object file one for AArch64?"""
    return arm64_obj.machine(path) == "arm64"


# The table of instructions each machine's functions are read by, here and by the verifier.
TABLES = {"x86-64": os.path.join(HERE, "..", "core", "x86.tab"), "arm64": os.path.join(HERE, "..", "arm64", "arm64.tab")}


# The writer and tools that take proofs apart must not turn an invalid
# separator into a good one. The independent verifiers check this again.
_BAD = re.compile(r'[\x00-\x1f\x7f-\xa0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000]')
_ARM = re.compile(r' *machine +arm64 *')
ITEM_TAGS = frozenset(('t', 'clear', 'd', 'k', 'q'))


def record(line):
    """One raw record, excluding its terminator."""
    if _BAD.search(line):
        raise ValueError('use ASCII spaces in a record and LF or CRLF between records')
    return line


def records(data):
    """Read original bytes. A bare CR remains in the record and fails validation."""
    if not data:
        return []
    text = data.decode('utf-8').replace('\r\n', '\n').removesuffix('\n')
    return [record(line) for line in text.split('\n')]


def proof_body(lines):
    """One function's declarations and items, without a section header."""
    if any(line.lstrip(' ').startswith('for ') for line in lines):
        raise ValueError('a proof fragment for one function cannot start another section')
    return lines


def sparse_row_from_dense(dense_tokens):
    """Convert dense row tokens `[const, c0, c1, ...]` to canonical sparse `CONST [COL:COEF ...]`."""
    k = dense_tokens[0]
    nz = [f"{i}:{c}" for i, c in enumerate(dense_tokens[1:]) if c != "0"]
    return k if not nz else f"{k} " + " ".join(nz)


def format_q_record(row_ids, steps, tag="q"):
    """Format one atomic `q` / `qdead` record, collapsing pure unit-weight linear chains."""
    if not steps:
        return f"{tag} " + " ".join(str(x) for x in row_ids)
    # Check whether steps collapse to a pure unit-weight sum (a=1, b=1, d=1, all weights == 1).
    if all(a == 1 and b == 1 and d == 1 for _, a, _, b, d in steps):
        nr = len(row_ids)
        ws = [{idx: 1} for idx in range(nr)]
        ok = True
        for i, _a, j, _b, _d in steps:
            if i >= len(ws) or j >= len(ws):
                ok = False
                break
            w = {}
            for k2, v2 in ws[i].items():
                w[k2] = w.get(k2, 0) + v2
            for k2, v2 in ws[j].items():
                w[k2] = w.get(k2, 0) + v2
            ws.append(w)
        if ok and len(ws[-1]) >= 2 and all(v == 1 for v in ws[-1].values()):
            return f"{tag} " + " ".join(str(row_ids[k2]) for k2 in ws[-1])
    rpart = " ".join(str(x) for x in row_ids)
    spart = " ".join(f"{i} {a} {j} {b} {d}" for i, a, j, b, d in steps)
    return f"{tag} {rpart} | {spart}"


def encode_proof_lines(lines, init_dict=None):
    """Prefix-preserving encoder turning relocatable internal `K <sparse>` and
    `Q <r0> ; <r1> [| i a j b d ...]` records into wire `d`, `k ID`, and `q ID... [| ...]`.
    Passes wire records (`for`, `place`, `t`, `d`, `k ID`, `q ...`, etc.) through as-is."""
    out = []
    row_ids = dict(init_dict) if init_dict is not None else {}

    def intern(r_str):
        rid = row_ids.get(r_str)
        if rid is None:
            rid = len(row_ids)
            row_ids[r_str] = rid
            out.append("d " + r_str)
        return rid

    seq = list(lines)
    idx = 0
    while idx < len(seq):
        line = seq[idx]
        if line == "t split" and idx + 1 < len(seq) and seq[idx + 1].startswith("K "):
            rid = intern(seq[idx + 1][2:])
            out.append("t split")
            out.append(f"k {rid}")
            idx += 2
            continue
        if line.startswith("for "):
            row_ids.clear()
            out.append(line)
        elif line.startswith("d "):
            r_str = line[2:]
            if r_str not in row_ids:
                row_ids[r_str] = len(row_ids)
            out.append(line)
        elif line.startswith("K "):
            rid = intern(line[2:])
            out.append(f"k {rid}")
        elif line.startswith("Q "):
            body = line[2:]
            if " | " in body:
                rpart, spart = body.split(" | ", 1)
                toks = [int(x) for x in spart.split()]
                steps = [tuple(toks[m : m + 5]) for m in range(0, len(toks), 5)]
            else:
                rpart, steps = body, []
            rows = [s.strip() for s in rpart.split(";")]
            rids = [intern(r) for r in rows]
            out.append(format_q_record(rids, steps))
        else:
            out.append(line)
        idx += 1
    return out


def record_text(lines):
    return ''.join(record(line)+'\n' for line in lines)


def write_records(path, lines):
    text = record_text(lines)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)


def table_of(lines):
    """The table the verifier is given with a statement: AArch64's where its functions say `machine arm64`,
    else x86-64's. (A statement's functions are all for one machine: `statement` refuses any other.)"""
    return TABLES["arm64" if any(map(_ARM.fullmatch, lines)) else "x86-64"]


def table_for(path):
    """The same, of a statement in a file."""
    with open(path, 'rb') as f: return table_of(records(f.read()))


class Scope:
    """Where an expression stands. `consts`: the specification's constants; `given`: the names given a meaning
    there (a definition's own, its `let`s, the name a list is made over), or None where that is not said (then
    no name is taken for a constant)."""
    def __init__(self, consts=(), given=None):
        self.consts, self.given = consts, given
    def with_name(self, x):
        return Scope(self.consts, None if self.given is None else self.given | {x})


def parse_forms(text):
    """Read the parenthesized terms emitted by sexp for the producer tools."""
    stack = [[]]
    for tok in re.findall(r"\(|\)|[^\s()]+", text):
        if tok == "(":
            stack.append([])
        elif tok == ")":
            if len(stack) == 1:
                raise ValueError('extra closing parenthesis')
            form = stack.pop()
            stack[-1].append(form)
        else:
            stack[-1].append(tok)
    if len(stack) != 1:
        raise ValueError('missing closing parenthesis')
    return stack[0]


def sexp(e, scope=None):
    """An expression as Reader.lean reads one. A constant is written as the number it is."""
    scope = scope or Scope()
    go = lambda x: sexp(x, scope)
    kind = e[0]
    if kind == "num": return f"(num {e[1]})"
    if kind == "name":
        if scope.given is not None and e[1] not in scope.given and e[1] in scope.consts: return f"(num {scope.consts[e[1]]})"
        return f"(name {e[1]})"
    if kind == "bin":
        if e[1] == "&&": return f"(ifx {go(e[2])} {go(e[3])} (bin == (num 0) (num 1)))"
        if e[1] == "||": return f"(ifx {go(e[2])} (bin == (num 0) (num 0)) {go(e[3])})"
        return f"(bin {e[1]} {go(e[2])} {go(e[3])})"
    if kind == "list": return "(" + " ".join(["list"] + [go(a) for a in e[1]]) + ")"
    if kind == "ifx": return f"(ifx {go(e[1])} {go(e[2])} {go(e[3])})"
    if kind == "index": return f"(index {go(e[1])} {go(e[2])})"
    if kind == "call": return "(call " + " ".join([e[1]] + [go(a) for a in e[2]]) + ")"
    if kind == "let":
        _, var, val_e, body_e = e
        inner = scope.with_name(var)
        return f"(let {var} {go(val_e)} {sexp(body_e, inner)})"
    if kind == "each":
        inner = scope.with_name(e[2])
        return f"(each {sexp(e[1], inner)} {e[2]} {go(e[3])} {go(e[4])})"
    if kind == "slice": return f"(slice {go(e[1])} {go(e[2])} {go(e[3])})"
    if kind == "with": return "(" + " ".join(["with", go(e[1])] + [go(x) for pair in e[2] for x in pair]) + ")"
    if kind == "record":
        if len({name for name, _ in e[1]}) != len(e[1]): raise SystemExit("statement: a record with a name twice")
        return "(" + " ".join(["record"] + [f"({name} {go(x)})" for name, x in e[1]]) + ")"
    if kind == "field": return f"(field {go(e[1])} {e[2]})"
    raise SystemExit(f"statement: an expression of a kind the verifier in Lean does not read yet: {e!r}")


def sexp_assert(e, scope=None):
    """Assertion S-expression preserving `(bin && ...)` / `(bin || ...)` for `Core.lean:establish`
    and `supposeList`, while lowering atomic comparisons via `sexp`."""
    if isinstance(e, tuple) and len(e) == 4 and e[0] == "bin" and e[1] in ("&&", "||"):
        return f"(bin {e[1]} {sexp_assert(e[2], scope)} {sexp_assert(e[3], scope)})"
    return sexp(e, scope)


def definition_lines(name, params, body, consts):
    """An Ode 2.0 `spec fn` as a `def` line: its `let`s one inside the next, then its value."""
    lets = [s[1] for s in body if s[0] == "set"]
    if len(set(params)) != len(params) or len(set(params + lets)) != len(params + lets):
        raise SystemExit(f"statement: the definition {name} gives a name twice")
    scope = Scope(consts, frozenset(params))
    text, closing = "", 0
    for s in body:
        if s[0] == "set":
            text += f"(let {s[1]} {sexp(s[2], scope)} "; closing += 1
            scope = scope.with_name(s[1])
        else:
            text += sexp(s[1], scope) + ")" * closing
    return [" ".join(["def", name] + params + ["=", text])]


def definitions(spec_text):
    """The Ode 2.0 `.acc` constants and `spec fn`s as the `def` lines Reader.lean reads."""
    consts, fns = ode.Spec(spec_text).consts, ode.Parser(spec_text).file()[1]
    out = [f"def {name} = (num {value})" for name, value in consts.items()]
    for name, (params, body) in fns.items():
        out += definition_lines(name, params, body, consts)
    return out


# Binder position and the one child in its scope, in what `sexp` writes.
_BINDERS = {'let': (1, 3), 'each': (2, 1)}


def term_shape(node, env, depth):
    if isinstance(node, str):
        return node
    head = node[0]
    if head == 'name':
        return f"(name {env.get(node[1], node[1])})"
    if head == 'record':
        fields = [f'({field} {term_shape(v, env, depth)})' for field, v in node[1:]]
        return '(' + ' '.join([head, *fields]) + ')'
    if head in _BINDERS:
        binder, child = _BINDERS[head]
        slot = f'@v{depth}'
        scoped = dict(env)
        scoped[node[binder]] = slot
        parts = [slot if i == binder else term_shape(part, scoped, depth + 1) if i == child
                 else term_shape(part, env, depth) for i, part in enumerate(node)]
    else:
        parts = [term_shape(part, env, depth) for part in node]
    return '(' + ' '.join(parts) + ')'


def definition_shape(line):
    """What a `def` line says, whatever names it gives to what it binds: equal for two that say the same.
    Only (name ...) follows a lexical binding, not a field or call."""
    header, body = line.split(' = ', 1)
    _, _, *formals = header.split()
    expr, = parse_forms(body)
    args = {name: f'@p{i}' for i, name in enumerate(formals)}
    return f'{len(formals)} = ' + term_shape(expr, args, 0)


WORDS = lambda x: ("call", "words", [x])
COUNTER = lambda x: ("call", "counter", [x])


def by_kind(e, kinds, name):
    """The expression with each argument's name replaced by what its kind makes it stand for. (`kinds`: for
    each such argument, the function that says what its name stands for.)"""
    if e[0] == "name": return kinds[e[1]](e) if e[1] in kinds else e
    if e[0] == "num": return e
    if e[0] == "bin": return ("bin", e[1], by_kind(e[2], kinds, name), by_kind(e[3], kinds, name))
    if e[0] == "ifx": return ("ifx", *(by_kind(a, kinds, name) for a in e[1:]))
    if e[0] in ("each", "let"):
        # The local name shadows an argument in the body only. Bounds
        # and the initializer are evaluated in the surrounding scope.
        var = e[2] if e[0] == "each" else e[1]
        inner = {a: use for a, use in kinds.items() if a != var}
        if e[0] == "each":
            return ("each", by_kind(e[1], inner, name), var, by_kind(e[3], kinds, name), by_kind(e[4], kinds, name))
        return ("let", var, by_kind(e[2], kinds, name), by_kind(e[3], inner, name))
    if e[0] == "call": return ("call", e[1], [by_kind(a, kinds, name) for a in e[2]])
    if e[0] == "list": return ("list", [by_kind(a, kinds, name) for a in e[1]])
    if e[0] == "with": return ("with", by_kind(e[1], kinds, name), [(by_kind(k, kinds, name), by_kind(v, kinds, name)) for k, v in e[2]])
    if e[0] == "index": return ("index", by_kind(e[1], kinds, name), by_kind(e[2], kinds, name))
    if e[0] == "slice":
        if e[1][0] == "name" and e[1][1] in kinds and kinds[e[1][1]] is WORDS:
            lo = ("bin", "*", ("num", 4), by_kind(e[2], kinds, name))
            hi = ("bin", "*", ("num", 4), by_kind(e[3], kinds, name))
            return ("call", "words", [("slice", e[1], lo, hi)])
        return ("slice", by_kind(e[1], kinds, name), by_kind(e[2], kinds, name), by_kind(e[3], kinds, name))
    if e[0] == "field":
        # (a field of an argument that is a record: that field's own expression, so that the record's other
        # fields are not worked out; each field of such a record has a value, so nothing is lost)
        inner = by_kind(e[1], kinds, name)
        if inner[0] == "record" and [x for field, x in inner[1] if field == e[2]]:
            return [x for field, x in inner[1] if field == e[2]][0]
        return ("field", inner, e[2])
    if e[0] == "record": return ("record", [(field, by_kind(x, kinds, name)) for field, x in e[1]])
    raise SystemExit(f"statement: the contract of {name}: beside arguments whose names stand for words, counters or records "
                     f"an expression of this form is not read yet: {e!r}")


def kinds_of(c, name):
    """Arguments whose names stand for word runs (`N u32`) or word-pair counters (`counter`)."""
    kinds = {}
    for arg, kind in c["args"]:
        m = re.fullmatch(r"(\d+) u32", kind)
        if kind == "counter": kinds[arg] = COUNTER
        elif m:
            if int(m[1]) < 1:
                raise SystemExit(f"statement: the contract of {name} has `{arg}: {kind}`, which holds no words")
            kinds[arg] = WORDS
    names = [arg for arg, _ in c["args"]]
    if len(set(names)) != len(names):
        raise SystemExit(f"statement: the contract of {name} has two arguments of one name")
    return kinds


def linear_expr(e, num_args, consts=None, _seen=()):
    """Parse a linear integer combination of number parameters (resolving non-shadowed integer constants):
    returns (const, {name: coeff}) or None."""
    if isinstance(e, int): return (e, {})                   # (the value of a constant)
    if e[0] == "num": return (e[1], {})
    if e[0] == "name" and e[1] in num_args: return (0, {e[1]: 1})
    if e[0] == "name" and consts and e[1] in consts and e[1] not in _seen:
        return linear_expr(consts[e[1]], num_args, consts, _seen + (e[1],))
    if e[0] == "bin" and e[1] in ("+", "-"):
        a, b = linear_expr(e[2], num_args, consts, _seen), linear_expr(e[3], num_args, consts, _seen)
        if a is None or b is None: return None
        sign = 1 if e[1] == "+" else -1
        c = dict(a[1])
        for k, v in b[1].items(): c[k] = c.get(k, 0) + sign * v
        return (a[0] + sign * b[0], c)
    if e[0] == "bin" and e[1] == "*":
        a, b = linear_expr(e[2], num_args, consts, _seen), linear_expr(e[3], num_args, consts, _seen)
        if a is None or b is None: return None
        if not a[1]: return (a[0] * b[0], {k: a[0] * v for k, v in b[1].items()})
        if not b[1]: return (b[0] * a[0], {k: b[0] * v for k, v in a[1].items()})
    return None


def stack_bits_spec(e, num_args):
    """Parse `BASE + STEP * bits((ARG - SUB) / DIV)` (with optional `- SUB` and `/ DIV`), or None."""
    if not (e[0] == "bin" and e[1] == "+" and e[2][0] == "num" and e[2][1] >= 0): return None
    base = e[2][1]
    rhs = e[3]
    if not (rhs[0] == "bin" and rhs[1] == "*" and rhs[2][0] == "num" and rhs[2][1] >= 0): return None
    step = rhs[2][1]
    call = rhs[3]
    if not (call[0] == "call" and call[1] == "bits" and len(call[2]) == 1): return None
    inner = call[2][0]
    sub, div = 0, 1
    if inner[0] == "bin" and inner[1] == "/" and inner[3][0] == "num" and inner[3][1] > 0:
        div = inner[3][1]
        inner = inner[2]
    if inner[0] == "bin" and inner[1] == "-" and inner[3][0] == "num" and inner[3][1] >= 0:
        sub = inner[3][1]
        inner = inner[2]
    if inner[0] == "name" and inner[1] in num_args:
        return (base, step, inner[1], sub, div)
    return None


def stack_lin_spec(e, num_args):
    """Parse `BASE + STEP * ((ARG - SUB) / DIV)` (with optional `- SUB` and `/ DIV`), or None."""
    if not (e[0] == "bin" and e[1] == "+" and e[2][0] == "num" and e[2][1] >= 0): return None
    base = e[2][1]
    rhs = e[3]
    if not (rhs[0] == "bin" and rhs[1] == "*" and rhs[2][0] == "num" and rhs[2][1] >= 0): return None
    step = rhs[2][1]
    inner = rhs[3]
    sub, div = 0, 1
    if inner[0] == "bin" and inner[1] == "/" and inner[3][0] == "num" and inner[3][1] > 0:
        div = inner[3][1]
        inner = inner[2]
    if inner[0] == "bin" and inner[1] == "-" and inner[3][0] == "num" and inner[3][1] >= 0:
        sub = inner[3][1]
        inner = inner[2]
    if inner[0] == "name" and inner[1] in num_args:
        return (base, step, inner[1], sub, div)
    return None


_X86_GPRS = frozenset(["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"])
_ARM64_GPRS = frozenset([f"x{i}" for i in range(31)] + ["sp"])
_X86_VECS = frozenset([f"{p}{i}" for p in ("xmm", "ymm") for i in range(16)] + [f"zmm{i}" for i in range(32)])
_ARM64_VECS = frozenset([f"v{i}" for i in range(32)])


def _vec_num(vname):
    return int(vname[3:] if vname.startswith(("xmm", "ymm", "zmm")) else vname[1:])


def _calling_lines(cc, name, arg_names, ret_expr, result_name, is_arm64):
    """Validate an optional `calling { ... }` block and emit `argregs`/`retreg`/`keeps`/`keepsvec`."""
    if cc is None:
        return []
    gprs = _ARM64_GPRS if is_arm64 else _X86_GPRS
    vecs = _ARM64_VECS if is_arm64 else _X86_VECS
    arch = "AArch64" if is_arm64 else "x86-64"
    forbidden = {"sp", "x30"} if is_arm64 else {"rsp"}

    def check_gpr(reg, role):
        if reg not in gprs:
            raise SystemExit(f"statement: the contract of {name}: calling `{role}` register {reg!r} is not an {arch} general register")
        if reg in forbidden:
            raise SystemExit(f"statement: the contract of {name}: calling `{role}` cannot use reserved register {reg!r}")

    out = []
    if cc["in"] is not None:
        assigned = cc["in"]
        extra = [p for p in assigned if p not in arg_names]
        if extra:
            raise SystemExit(f"statement: the contract of {name}: calling `in` assigns unknown parameter(s): {', '.join(extra)}")
        missing = [p for p in arg_names if p not in assigned]
        if missing:
            raise SystemExit(f"statement: the contract of {name}: calling `in` must assign every parameter (missing: {', '.join(missing)})")
        regs = [assigned[p] for p in arg_names]
        seen = set()
        for reg in regs:
            check_gpr(reg, "in")
            if reg in seen:
                raise SystemExit(f"statement: the contract of {name}: calling `in` uses register {reg!r} more than once")
            seen.add(reg)
        out.append("argregs" + (" " + " ".join(regs) if regs else ""))

    if cc["out"] is not None:
        default_ret = "x0" if is_arm64 else "rax"
        if result_name is not None:
            if cc["out"] != default_ret:
                raise SystemExit(f"statement: the contract of {name}: calling `out` cannot be used with abstract `returns {result_name}`")
        else:
            if ret_expr is None:
                raise SystemExit(f"statement: the contract of {name}: calling `out` requires a `returns EXPR` clause")
            check_gpr(cc["out"], "out")
            out.append(f"retreg {cc['out']}")

    if cc["preserves"] is not None:
        seen = set()
        for reg in cc["preserves"]:
            check_gpr(reg, "preserves")
            if reg in seen:
                raise SystemExit(f"statement: the contract of {name}: calling `preserves` lists register {reg!r} more than once")
            seen.add(reg)
        out.append("keeps" + (" " + " ".join(cc["preserves"]) if cc["preserves"] else ""))

    if ret_expr is not None or result_name is not None:
        eff_ret = cc["out"] if cc["out"] is not None else ("x0" if is_arm64 else "rax")
        eff_keeps = cc["preserves"] if cc["preserves"] is not None else (
            [f"x{i}" for i in range(19, 30)] if is_arm64 else ["rbx", "rbp", "r12", "r13", "r14", "r15"]
        )
        if eff_ret in eff_keeps:
            raise SystemExit(f"statement: the contract of {name}: calling `out` register {eff_ret!r} cannot also be in `preserves`")

    if cc["preserves_vec"] is not None:
        seen_idx = set()
        for vreg in cc["preserves_vec"]:
            if vreg not in vecs:
                raise SystemExit(f"statement: the contract of {name}: calling `preserves_vec` register {vreg!r} is not an {arch} vector register")
            idx = _vec_num(vreg)
            if idx in seen_idx:
                raise SystemExit(f"statement: the contract of {name}: calling `preserves_vec` lists vector register {idx} more than once ({vreg!r})")
            seen_idx.add(idx)
        out.append("keepsvec" + (" " + " ".join(cc["preserves_vec"]) if cc["preserves_vec"] else ""))

    return out


def contract_lines(c, name, consts=(), is_arm64=False):
    """A contract as the lines Reader.lean reads."""
    out = []
    kinds = kinds_of(c, name)
    names = [arg for arg, _ in c["args"]]
    u32_runs = {arg: int(kind.split()[0]) for arg, kind in c["args"] if re.fullmatch(r"\d+ u32", kind)}
    # `returns r`, r no name of the specification's (LANGUAGE.md): the number returned is called r in `ensures` lines.
    r = c["returns"]
    result = c.get("result_name") or (r[1] if r is not None and r[0] == "name" and r[1] not in names and r[1] not in consts else None)
    # A run an `ensures` speaks of is written. In the account in Lean the function may write it
    # and never reads it (unless `inout`), and nothing is said of what the run held before.
    # (An array of words may be promised in parts, which make up all of it: it counts once, at its first part.)
    written = [leaf["name"] for leaf in c["leaves"] if leaf["part"] is None or leaf["part"][0] == ("num", 0)]
    if len(set(written)) != len(written): raise SystemExit(f"statement: the contract of {name} has two `ensures` of one run: the verifier in Lean does not read that yet")
    arg_kind_map = dict(c["args"])
    # The postcondition says what is written, not who may read the old bytes.
    modes = c["ref_modes"]
    for arg, mode in modes.items():
        if mode in ("out", "mut") and arg not in written:
            raise SystemExit(
                f"statement: {name}: give the contents of `{mode}` parameter `{arg}` in `ensures {arg} == ...`"
            )
    # The word equations view a u64 as a counter. Its entry value is
    # still a number in one register, including in linear bounds.
    num_args = {arg for arg, kind in c['args'] if kind in ('number', 'counter')}
    inout_args = set()
    for arg, kind in c["args"]:
        m = re.fullmatch(r"(\w+) bytes", kind)
        if arg in num_args and arg not in written: out.append(f"arg {arg} number")
        elif m and not m.group(1).isdigit() and arg not in written: out.append(f"arg {arg} bytes {m.group(1)}")
        elif m and not m.group(1).isdigit() and arg in written:
            raise SystemExit(
                f"statement: {name}: writable byte output `{arg}: {kind}` must have a fixed literal byte count "
                f"(e.g. `{arg}: 512 bytes`), not a variable length `{m.group(1)}`"
            )
        elif m and m.group(1).isdigit() and arg in written:
            if modes.get(arg) == "mut":
                inout_args.add(arg)
                out.append(f"arg {arg} inout {int(m.group(1))}")
            else:
                out.append(f"arg {arg} out {int(m.group(1))}")
        elif m and m.group(1).isdigit() and arg not in written: out.append(f"arg {arg} bytes {int(m.group(1))}")
        elif arg in u32_runs:
            if arg in written:
                mode = modes.get(arg)
                if mode == "mut":
                    access = "inout"
                    inout_args.add(arg)
                elif mode == "out":
                    access = "out"
                else:
                    raise SystemExit(f"statement: {name}: written `[N]u32` parameter `{arg}` must be `out` or `mut`")
            else:
                access = "fixed"
            out.append(f"arg {arg} {access} {4 * u32_runs[arg]}")
        else: raise SystemExit(f"statement: {name}: an argument of a kind the verifier in Lean does not read yet: {arg}: {kind}")
    for what in c["needs"]:
        if not re.fullmatch(r"[a-z0-9]+", what): raise SystemExit(f"statement: the contract of {name} has a `needs` line the verifier in Lean does not read yet")
        out.append(f"needs {what}")
    def _fmt_req_expr(ex):
        if not isinstance(ex, tuple) or not ex:
            return str(ex)
        k = ex[0]
        if k == "num": return str(ex[1])
        if k == "name": return str(ex[1])
        if k == "bin": return f"{_fmt_req_expr(ex[2])} {ex[1]} {_fmt_req_expr(ex[3])}"
        if k == "call": return f"{ex[1]}({', '.join(_fmt_req_expr(a) for a in ex[2])})"
        if k == "index": return f"{_fmt_req_expr(ex[1])}[{_fmt_req_expr(ex[2])}]"
        if k == "un": return f"{ex[1]}{_fmt_req_expr(ex[2])}"
        return str(ex)

    def _req_why(ex):
        if not isinstance(ex, tuple) or not ex:
            return "not a linear comparison over numeric parameters"
        k = ex[0]
        if k == "call":
            return f"call to `{ex[1]}(...)` is not allowed in `requires`"
        if k == "index":
            return "buffer indexing is not allowed in `requires`"
        if k == "bin":
            if ex[1] in ("||", "&&"):
                return f"boolean `{ex[1]}` is not allowed in `requires` (write separate `requires` clauses)"
            if ex[1] in ("%", "/", "&", "|", "^", "<<", ">>", "*%"):
                return f"operator `{ex[1]}` is not linear in `requires` (use `aligned(x, A)` for alignment)"
            for sub in (ex[2], ex[3]):
                w = _req_why(sub)
                if "is not allowed" in w or "is not linear" in w:
                    return w
        return "not a linear expression over numeric parameters"

    numbers = {x: (lambda _, v=v: v if isinstance(v, tuple) else ("num", v)) for x, v in dict(consts).items() if x not in names}
    for e in c["asks"]:
        e = by_kind(e, numbers, name)                           # (a constant is the number it is)
        # `requires NAME >= K`, `requires NAME < K`: what the caller sees to, of a number in a register
        # (`NAME <= K` is `NAME < K + 1`)
        if (e[0] == "bin" and e[1] in (">=", "<") and e[2][0] == "name" and e[2][1] in num_args
                and e[3][0] == "num" and 0 <= e[3][1] < 2 ** 64): out.append(f"{'atleast' if e[1] == '>=' else 'below'} {e[2][1]} {e[3][1]}")
        elif (e[0] == "bin" and e[1] == "<=" and e[2][0] == "name" and e[2][1] in num_args
                and e[3][0] == "num" and 0 <= e[3][1] < 2 ** 64 - 1): out.append(f"below {e[2][1]} {e[3][1] + 1}")
        elif (e[0] == "bin" and e[1] == "<=" and e[2][0] == "bin" and e[2][1] == "+"
                and e[2][2][0] == "bin" and e[2][2][1] == "*"
                and e[2][2][2][0] == "num" and e[2][2][2][1] > 0
                and e[2][2][3][0] == "name" and e[2][2][3][1] in num_args
                and e[2][3][0] == "num" and e[3][0] == "num"
                and 0 <= e[2][3][1] <= e[3][1] and (e[3][1] - e[2][3][1]) // e[2][2][2][1] < 2 ** 64 - 1):
            out.append(f"below {e[2][2][3][1]} {(e[3][1] - e[2][3][1]) // e[2][2][2][1] + 1}")
        elif e[0] == "bin" and e[1] == "==":
            la, lb = linear_expr(e[2], num_args, consts), linear_expr(e[3], num_args, consts)
            if la is None or lb is None:
                raise SystemExit(
                    f"statement: the contract of {name} has a `requires` the verifier in Lean does not read yet: "
                    f"`requires {_fmt_req_expr(e)}` ({_req_why(e)})"
                )
            for k, cs in (
                (lb[0] - la[0], {a: lb[1].get(a, 0) - la[1].get(a, 0) for a in set(la[1]) | set(lb[1])}),
                (la[0] - lb[0], {a: la[1].get(a, 0) - lb[1].get(a, 0) for a in set(la[1]) | set(lb[1])}),
            ):
                pairs = " ".join(f"{a} {cs[a]}" for a, _ in c["args"] if cs.get(a, 0) != 0)
                out.append(f"linpre {k}" + (f" {pairs}" if pairs else ""))
        elif e[0] == "bin" and e[1] in ("<=", "<", ">=", ">"):
            la, lb = linear_expr(e[2], num_args, consts), linear_expr(e[3], num_args, consts)
            if la is None or lb is None:
                raise SystemExit(
                    f"statement: the contract of {name} has a `requires` the verifier in Lean does not read yet: "
                    f"`requires {_fmt_req_expr(e)}` ({_req_why(e)})"
                )
            if e[1] in ("<=", "<"):
                k = lb[0] - la[0] - (1 if e[1] == "<" else 0)
                cs = {a: lb[1].get(a, 0) - la[1].get(a, 0) for a in set(la[1]) | set(lb[1])}
            else:
                k = la[0] - lb[0] - (1 if e[1] == ">" else 0)
                cs = {a: la[1].get(a, 0) - lb[1].get(a, 0) for a in set(la[1]) | set(lb[1])}
            pairs = " ".join(f"{a} {cs[a]}" for a, _ in c["args"] if cs.get(a, 0) != 0)
            out.append(f"linpre {k}" + (f" {pairs}" if pairs else ""))
        else:
            raise SystemExit(
                f"statement: the contract of {name} has a `requires` the verifier in Lean does not read yet: "
                f"`requires {_fmt_req_expr(e)}` ({_req_why(e)})"
            )
    if c["decreases"]:
        if c["decreases"][0] == "name" and c["decreases"][1] in num_args:
            out.append(f"fndecreases {c['decreases'][1]}")
        else:
            raise SystemExit(f"statement: the contract of {name} has a `decreases` line the verifier in Lean does not read yet")
    # What is written is taken to overlap nothing else given (the account in Lean asks it of the caller), so the
    # contract must ask it of the caller too via `requires disjoint(..., G)` (for any power-of-two granule G >= 1).
    all_params = [arg for arg, _ in c["args"]]
    addresses = [arg for arg in names if arg not in num_args]
    dj_clauses = c.get("disjoint") or []
    dj_pairs = ode.disjoint_pairs(c)
    if written and len(addresses) > 1:
        missing = [(w, o) for w in written for o in addresses if o != w and ((w, o) if w < o else (o, w)) not in dj_pairs]
        if missing:
            raise SystemExit(f"statement: the contract of {name} does not say `requires disjoint({', '.join(addresses)}, 1)`: what it writes is taken to overlap nothing else it is given")
    seen_aligns = set()
    for aname, al in (c.get("aligns") or []):
        if aname not in all_params:
            raise SystemExit(f"statement: the contract of {name} has `requires aligned({aname}, {al})`, but `{aname}` is not a parameter")
        if al < 2 or (al & (al - 1)) != 0:
            raise SystemExit(f"statement: the contract of {name} has invalid alignment {al} for `{aname}` (must be a power of two >= 2)")
        if (aname, al) not in seen_aligns:
            seen_aligns.add((aname, al))
            out.append(f"align {aname} {al}")
    for aname in u32_runs:
        if (aname, 4) not in seen_aligns:
            seen_aligns.add((aname, 4))
            out.append(f"align {aname} 4")
    seen_dj = set()
    for bufs, gran in dj_clauses:
        if gran < 1 or (gran & (gran - 1)) != 0:
            raise SystemExit(f"statement: the contract of {name} has invalid `disjoint` granule {gran} (must be a power of two >= 1)")
        if len(set(bufs)) != len(bufs):
            raise SystemExit(f"statement: the contract of {name} lists a buffer twice in `requires disjoint(...)`")
        for b in bufs:
            if b not in addresses:
                raise SystemExit(f"statement: the contract of {name} has `requires disjoint(...)` naming `{b}`, which is not a buffer parameter")
        for i in range(len(bufs)):
            for j in range(i + 1, len(bufs)):
                pair = (bufs[i], bufs[j], gran)
                if pair not in seen_dj:
                    seen_dj.add(pair)
                    out.append(f"disjoint {bufs[i]} {bufs[j]} {gran}")
    # A contract promises that which instructions run and which addresses are touched depend on nothing it is
    # given, but for what a `trace depends on` line names: not on the bytes of a run, and not on a number in a
    # register. In the account in Lean the bytes of a run given to read are not marked (nothing secret), but
    # for a run that a `hidden` line names; and the register of a number given is not marked, but for a number
    # that a `hidden` line names. So a run that is only read, and a number, that `trace depends on` does not
    # name is `hidden`.
    # (An address is never hidden: the function reads or writes there, so it shows. Of a run that is written
    # nothing is asked: what is read of it is taken as marked.)
    out_only = set(written) - inout_args
    for arg in c["trace"]:
        if arg not in names: raise SystemExit(f"statement: the contract of {name}: `trace depends on {arg}`, and {arg} is no argument")
    out += [f"hidden {arg}" for arg in addresses if arg not in c["trace"] and arg not in out_only]
    out += [f"hidden {arg}" for arg in names if arg in num_args and arg not in c["trace"]]
    if [arg for arg in out_only if arg in c["trace"] and arg not in kinds]: raise SystemExit(f"statement: the contract of {name}: the trace depends on a run it writes: the verifier in Lean does not read that yet")
    # A name in an expression of the contract that is no argument's and is a constant of the specification is
    # that constant (as in a definition).
    scope = Scope(consts, frozenset(names) | frozenset(kinds))
    for te in c.get("trace_exprs", []):
        out.append("traceexpr " + sexp(by_kind(te, kinds, name), scope))
    if c.get("result_dep") is not None:
        if result is None:
            raise SystemExit(f"statement: the contract of {name} has `result depends on`, which applies only to `returns NAME` with no expression")
        for arg in c["result_dep"]:
            if arg not in names:
                raise SystemExit(f"statement: the contract of {name}: `result depends on {arg}`, and {arg} is no argument")
        res_allow = set(c["trace"]) | set(c["result_dep"])
        res_hidden = [arg for arg in addresses if arg not in res_allow and arg not in out_only]
        res_hidden += [arg for arg in names if arg in num_args and arg not in res_allow]
        out.append("resultdep" + (" " + " ".join(res_hidden) if res_hidden else ""))
    if result is not None: out.append(f"result {result}")
    elif r is not None: out.append("returns " + sexp(by_kind(r, kinds, name), scope))
    if c.get("ret_below") is not None: out.append(f"retbelow {c['ret_below']}")
    if c.get("ret_from"): out.append(f"retfrom {c['ret_from']}")
    for ob_run, ob_off, ob_sz, ob_bd in c.get("out_bounds", ()):
        out.append(f"outbelow {ob_run} {ob_off} {ob_sz} {ob_bd}")
    for rb_run, rb_off, rb_sz, rb_bd in c.get("reg_bounds", ()):
        out.append(f"rbelow {rb_run} {rb_off} {rb_sz} {rb_bd}")
    pf_scope = scope.with_name("result")
    if result is not None:
        pf_scope = pf_scope.with_name(result)
    for pf in c.get("post_facts", ()):
        out.append("postfact " + sexp_assert(pf, pf_scope))
    for leaf in c["leaves"]:
        if leaf["name"] in kinds:
            # a whole run of words: its bytes are those of the words said, the lowest byte of each first
            # (of a part of it: the bytes it begins at and how many it has come first)
            part = ""
            if leaf["part"] is not None:
                lo, hi = (bound[1] for bound in leaf["part"])
                part = f"{4 * lo} {4 * (hi - lo)} "
            out.append(f"ensuresw {leaf['name']} {part}" + sexp(("call", "bytes_of", [by_kind(leaf["expr"], kinds, name)]), scope))
            continue
        arg_kind = arg_kind_map.get(leaf["name"])
        if (leaf['part'] is None and leaf['expr'][:2] == ('call', 'bytes_of')
                and re.fullmatch(r'\d+ bytes', arg_kind or '')):
            # Explicit serialization of a word result uses the same word
            # rule as [N]u32, without changing a byte buffer's alignment.
            expr = by_kind(leaf['expr'], kinds, name) if kinds else leaf['expr']
            out.append(f"ensuresw {leaf['name']} " + sexp(expr, scope))
            continue
        if arg_kind is None:
            raise SystemExit(
                f"statement: the contract of {name} has `ensures {leaf['name']} = ...`, "
                f"but `{leaf['name']}` is not a parameter of `{name}` (use `ensures result = ...` for the return value)"
            )
        m_fixed = re.fullmatch(r"(\d+) bytes", arg_kind)
        if m_fixed is None:
            if leaf["part"] is None:
                raise SystemExit(
                    f"statement: the contract of {name} has `ensures {leaf['name']} = ...` on `{arg_kind}`; "
                    f"variable-length byte buffers require an explicit slice `ensures {leaf['name']}[lo .. hi] = ...`"
                )
            lo, hi = leaf["part"]
        else:
            count = int(m_fixed.group(1))
            lo, hi = leaf["part"] if leaf["part"] is not None else (("num", 0), ("num", count))
        out.append(f"ensures {leaf['name']} {sexp(lo, scope)} {sexp(hi, scope)} {sexp(by_kind(leaf['expr'], kinds, name), scope)}")
    if isinstance(c["stack"], int):
        out.append(f"stack {c['stack']}")
    elif isinstance(c["stack"], tuple) and c["stack"][0] == "grows":
        sb = stack_bits_spec(c["stack"][1], num_args)
        if sb is not None:
            base, step, arg, sub, div = sb
            out.append(f"stack {base}")
            out.append(f"stackbits {step} {arg} {sub} {div}")
        else:
            sl = stack_lin_spec(c["stack"][1], num_args)
            if sl is None:
                raise SystemExit(f"statement: the contract of {name} has a `stack` formula the verifier in Lean does not read yet")
            base, step, arg, sub, div = sl
            out.append(f"stack {base}")
            out.append(f"stacklin {step} {arg} {sub} {div}")
    else:
        raise SystemExit(f"statement: the contract of {name} has a `stack` line the verifier in Lean does not read yet")
    out += _calling_lines(c.get("calling"), name, names, r, result, is_arm64)
    return out


def for_verifiers(lines, chosen=None):
    """The lines, but for those that a verifier reads itself from a text: the contract of each function that is assumed to
    keep one, and, of the CHOSEN text, the contract of the last function and the definitions."""
    assumed = {line.split()[1] for line in lines if line.startswith("assume ")}
    theirs = set() if chosen is None else {f"def {name}" for name in ode.Parser(chosen).file()[1]}
    last = max((i for i, line in enumerate(lines) if line.startswith("fn ")), default=-1)
    out, there = [], True
    for i, line in enumerate(lines):
        kind = line.split()[0]
        if kind == "fn":
            there = line.split()[1] not in assumed
        if kind == "assume":
            keep = True
        elif kind == "def":
            keep = " ".join(line.split()[:2]) not in theirs
        elif chosen is not None and i > last:
            keep = kind in ("i", "machine", "data")
        else:
            keep = there
        if keep:
            out.append(line)
    return out


def assumed_lines(symbol, text, names, arm):
    """A function that is assumed to keep the contract in this text: its lines, and those of the definitions that the
    statement has not already. NAMES: the names that the definitions of the text have in the statement."""
    spec = ode.Spec(text)
    (contract,) = spec.contracts.values()
    called = re.compile(r"(?<=\(call )[^ ()]+")
    here = lambda line: called.sub(lambda m: names.get(m[0], m[0]), line)
    defs = {}
    for line in definitions(text):
        _, name, rest = line.split(" ", 2)
        if name not in spec.consts:
            defs[names.get(name, name)] = here(f"def {names.get(name, name)} {rest}")
    lines = [" ".join(["assume", symbol, *defs]), f"fn {symbol}"]
    if arm:
        lines.append("machine arm64")
    lines += [here(line) for line in contract_lines(contract, symbol, spec.consts, is_arm64=arm)]
    return lines, defs


def question(folder, lines, proof, *, assumed={}, chosen=None):
    """The arguments that ask a verifier whether the functions of these LINES meet their contracts, by the PROOF in a file.
    CHOSEN: a function's name and the text of its contract, where the verifier is to read that itself. ASSUMED: as for
    `statement`; it reads those texts too. The files are written in FOLDER."""
    def put(name, text):
        path = os.path.join(folder, name)
        with open(path, "w", encoding="utf-8", newline="") as f: f.write(text)
        return path
    asked = put("asked.statement", record_text(for_verifiers(lines, chosen and chosen[1])))
    texts = [put(f"assumed{k}.acc", text) for k, (text, _) in enumerate(assumed.values())]
    if chosen is None: return [table_of(lines), asked, proof, *texts]
    return ["--function", table_of(lines), put("chosen.acc", chosen[1]), chosen[0], asked, proof, *texts]


def accepted(said, assumed=()):
    """Does this answer of a verifier say that the functions meet their contracts, on no other condition than these?"""
    return said.startswith("shown") if not assumed else said.split() == ["requires", *assumed]


def called(obj, symbol):
    """The functions SYMBOL calls (or tail-jumps to), by name, in order of first mention."""
    if arm64(obj): return arm64_obj.called(obj, symbol)
    out = []
    for _, _, text in kdecode.read(obj, symbol, 0, 0)[0]:
        m = re.fullmatch(r"\.(?:call|jmp) (\S+)", text)
        if m and not m.group(1).startswith("0x") and m.group(1) not in out: out.append(m.group(1))
    return out


def ordered(functions, *, assumed=()):
    """The functions [(object, symbol)], each after those it calls. A function called must be among them, or among those
    that are assumed to keep a contract; a ring of calls is refused. (Only a help to whoever asks: the verifier refuses a
    call of a function it has not shown before, whatever the order here.)"""
    obj_of = {}
    for obj, symbol in functions:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.$]*", symbol): raise SystemExit(f"statement: a function's name that is no plain name: {symbol!r}")
        if symbol in obj_of or symbol in assumed: raise SystemExit(f"statement: two functions are named {symbol}")
        obj_of[symbol] = obj
    calls = {symbol: called(obj, symbol) for obj, symbol in functions}
    out = []
    def visit(symbol, path):
        if symbol in path: raise SystemExit(f"statement: a ring of calls: {' -> '.join(path + [symbol])}")
        if symbol in out: return
        for name in calls[symbol]:
            if name == symbol or name in assumed: continue
            if name not in calls: raise SystemExit(f"statement: {symbol} calls {name}, which is not among the functions to be shown")
            visit(name, path + [symbol])
        out.append(symbol)
    for _, symbol in functions: visit(symbol, [])
    return [(obj_of[symbol], symbol) for symbol in out]


def one_line(line):
    """A line of the statement is one line. (A function's name comes from the file's table of names, which is
    its maker's: a name with a line break in it would put a line of the maker's own into what is to be shown.
    The reader of code refuses such a name already, since a row's text with it is no instance of the row.)"""
    if not line or any(ch in line for ch in "\n\r\x0b\x0c\x1c\x1d\x1e\x85\u2028\u2029") or not line.isprintable():
        raise SystemExit(f"statement: a line with a line break or a character that is not printed in it: {line!r}")
    return line


def takes_data(rows):
    """Does the function take an address in its file's read-only data (`lea reg, [rip + data]`)?"""
    return any(r[2].split()[0] == ".lea_data" for r in rows)


def pieces(functions, *, assumed=()):
    """The read-only data of the object files in which a function to be shown takes an address:
    [(object, the boundary the data lies on, its bytes)], each file once, in the order of the functions (a
    function after those it calls). A file's number in the statement is its place in this list."""
    out, seen = [], set()
    for obj, symbol in ordered(functions, assumed=assumed):
        if arm64(obj): continue           # (no row of the AArch64 table takes an address in a file's data yet)
        rows, rodata = kdecode.read(obj, symbol, 0, 0)
        if takes_data(rows) and os.path.realpath(obj) not in seen:
            seen.add(os.path.realpath(obj))
            out.append((obj, kdecode.boundary(obj, symbol), bytes(rodata)))
    return out


def statement(spec_text, functions, *, assumed={}, target=None):
    """The lines that say what is to be shown of the functions [(object, symbol)]: the read-only data of
    the object files, where a function takes an address there; each function's instructions and its
    contract, a function after those it calls; then the definitions. ASSUMED: the functions that are not there, and
    are assumed to keep a contract: {symbol: (its text, the names of its definitions here)}."""
    out = []
    spec = ode.Spec(spec_text)
    if len({arm64(obj) for obj, _ in functions}) > 1: raise SystemExit("statement: functions for x86-64 and for AArch64 in one statement")
    # A function may read the read-only data of the program's object files. The statement gives each file's
    # bytes once, before the functions, with the boundary they lie on; what is shown holds wherever the
    # program is loaded (those bytes in memory, each file's at the address its instructions take).
    files = pieces(functions, assumed=assumed)
    number = {os.path.realpath(obj): k for k, (obj, _, _) in enumerate(files)}
    for _, align, rodata in files: out.append(f"piece {align} {rodata.hex().upper()}")
    # When only the runner calls the functions that are assumed, it supplies the target.
    if target is not None and (target not in TABLES or any(arm64(p) != (target == 'arm64') for p, _ in functions)):
        raise ValueError('statement: machine differs from the selected target')
    if assumed and not functions and target is None:
        raise ValueError('statement: functions that are assumed need a target')
    known = {line.split()[1]: line for line in definitions(spec_text)}
    for symbol, (text, names) in assumed.items():
        lines, defs = assumed_lines(symbol, text, names, arm64(functions[0][0]) if functions else target == 'arm64')
        out += lines
        known = defs | known
    for obj, symbol in ordered(functions, assumed=assumed):
        out.append(f"fn {symbol}")
        if arm64(obj):
            # A function for AArch64: its machine, its instructions by the AArch64 table, its contract.
            out.append("machine arm64")
            for a, b, text, need in arm64_obj.read_with_needs(obj, symbol):
                out.append(f"i {a} {b} needs={need} {text}" if need else f"i {a} {b} {text}")
            if symbol not in spec.contracts: raise SystemExit(f"statement: no contract of {symbol} in the specification")
            out += contract_lines(spec.contracts[symbol], symbol, spec.consts, is_arm64=True)
            continue
        rows, rodata = kdecode.read_with_needs(obj, symbol, 0, 0)
        # A function that takes an address in its file's data says which file's it is (before its instructions).
        if takes_data(rows): out.append(f"data {number[os.path.realpath(obj)]}")
        for a, b, text, need in rows:
            out.append(f"i {a} {b} needs={need} {text}" if need else f"i {a} {b} {text}")
        if symbol not in spec.contracts: raise SystemExit(f"statement: no contract of {symbol} in the specification")
        out += contract_lines(spec.contracts[symbol], symbol, spec.consts, is_arm64=False)
    return [one_line(l) for l in [*out, *known.values()]]


def functions_of(words):
    """OBJECT:SYMBOL words as [(object, symbol)]."""
    out = []
    for w in words:
        obj, _, symbol = w.rpartition(":")
        if not obj or not symbol: raise SystemExit(f"statement: {w}: write OBJECT:SYMBOL")
        out.append((obj, symbol))
    return out


if __name__ == "__main__":
    if len(sys.argv) < 4: raise SystemExit(__doc__)
    spec, out = sys.argv[1:3]
    with open(spec) as f: lines = statement(f.read(), functions_of(sys.argv[3:]))
    write_records(out, lines)
