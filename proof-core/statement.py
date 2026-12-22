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
    no name is taken for a constant). `local`: inside a definition, its sequences {name: the things the
    definition it is lifted to is used with before the place}; `own`: the definition's name; `before`: inside
    a sequence's second equation, (the sequence's name, the name of the place before)."""
    def __init__(self, consts=(), given=None, local=None, own=None, before=None):
        self.consts, self.given, self.local, self.own, self.before = consts, given, local or {}, own, before
    def with_name(self, x):
        if self.local and any(x in things for things in self.local.values()):
            raise SystemExit(f"statement: {self.own}: the name {x} is given twice in a definition with sequences: the verifier in Lean does not read that yet")
        return Scope(self.consts, None if self.given is None else self.given | {x}, self.local, self.own, self.before)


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


def sexp(e, seqs={}, scope=None):
    """An expression as Reader.lean reads one. `seqs`: the specification's sequences, each with how many things
    it is of; NAME(x)[k], the sequence's value at place k, is written as the use NAME(x, k) of the
    definition the sequence is (sequence_def). A constant is written as the use of the definition it is, of
    nothing."""
    scope = scope or Scope()
    go = lambda x: sexp(x, seqs, scope)
    kind = e[0]
    if kind == "num": return f"(num {e[1]})"
    if kind == "name":
        if e[1] in scope.local: raise SystemExit(f"statement: {scope.own}: the sequence {e[1]} is used other than at a place of it")
        if scope.given is not None and e[1] not in scope.given and e[1] in scope.consts: return f"(call {e[1]})"
        return f"(name {e[1]})"
    if kind == "bin":
        if e[1] == "&&": return f"(ifx {go(e[2])} {go(e[3])} (bin == (num 0) (num 1)))"
        if e[1] == "||": return f"(ifx {go(e[2])} (bin == (num 0) (num 0)) {go(e[3])})"
        return f"(bin {e[1]} {go(e[2])} {go(e[3])})"
    if kind == "list": return "(" + " ".join(["list"] + [go(a) for a in e[1]]) + ")"
    if kind == "ifx": return f"(ifx {go(e[1])} {go(e[2])} {go(e[3])})"
    if kind == "index":
        if e[1][0] == "name" and e[1][1] in scope.local:
            # a definition's own sequence at a place: the use of the definition it is lifted to; inside its
            # second equation, the value at the place before is had once, by a `let` (lifted)
            if scope.before == (e[1][1], e[2][1] if e[2][0] == "name" else None): return f"(name {e[1][1]})"
            return "(call " + " ".join([f"{scope.own}.{e[1][1]}"] + [f"(name {x})" for x in scope.local[e[1][1]]] + [go(e[2])]) + ")"
        if e[1][0] == "call" and e[1][1] in seqs and len(e[1][2]) == seqs[e[1][1]]:
            return "(call " + " ".join([e[1][1]] + [go(a) for a in e[1][2]] + [go(e[2])]) + ")"
        return f"(index {go(e[1])} {go(e[2])})"
    if kind == "call":
        if e[1] in seqs and len(e[2]) != seqs[e[1]] + 1:
            raise SystemExit(f"statement: the sequence {e[1]} is used other than at one place of it: the verifier in Lean does not read that yet")
        return "(call " + " ".join([e[1]] + [go(a) for a in e[2]]) + ")"
    if kind == "let":
        _, var, val_e, body_e = e
        inner = scope.with_name(var)
        return f"(let {var} {go(val_e)} {sexp(body_e, seqs, inner)})"
    if kind == "each":
        inner = scope.with_name(e[2])
        return f"(each {sexp(e[1], seqs, inner)} {e[2]} {go(e[3])} {go(e[4])})"
    if kind == "slice": return f"(slice {go(e[1])} {go(e[2])} {go(e[3])})"
    if kind == "with": return "(" + " ".join(["with", go(e[1])] + [go(x) for pair in e[2] for x in pair]) + ")"
    if kind == "record":
        if len({name for name, _ in e[1]}) != len(e[1]): raise SystemExit("statement: a record with a name twice")
        return "(" + " ".join(["record"] + [f"({name} {go(x)})" for name, x in e[1]]) + ")"
    if kind == "field": return f"(field {go(e[1])} {e[2]})"
    if kind == "the":
        _, which, var, among, cond = e
        inner = scope.with_name(var)
        if among[0] == "range": return f"(thenumber {which} {var} {go(among[1])} {go(among[2])} {sexp(cond, seqs, inner)})"
        return f"(thepower {which} {var} {sexp(cond, seqs, inner)})"
    raise SystemExit(f"statement: an expression of a kind the verifier in Lean does not read yet: {e!r}")


def sexp_assert(e, seqs={}, scope=None):
    """Assertion S-expression preserving `(bin && ...)` / `(bin || ...)` for `Core.lean:establish`
    and `supposeList`, while lowering atomic comparisons via `sexp`."""
    if isinstance(e, tuple) and len(e) == 4 and e[0] == "bin" and e[1] in ("&&", "||"):
        return f"(bin {e[1]} {sexp_assert(e[2], seqs, scope)} {sexp_assert(e[3], seqs, scope)})"
    return sexp(e, seqs, scope)


def fresh(name, taken):
    while name in taken: name += "_"
    return name


def definition_lines(name, params, body, seqs, consts):
    """An Ode 2.0 `spec fn` as a `def` line: its `let`s one inside the next, then its value."""
    kinds = [s[0] for s in body]
    if "fails" in kinds: raise SystemExit(f"statement: the definition {name} has `fails`, which the verifier in Lean does not read yet")
    lets = [s[1] for s in body if s[0] == "set"]
    if len(set(params)) != len(params) or len(set(params + lets)) != len(params + lets):
        raise SystemExit(f"statement: the definition {name} gives a name twice")
    scope = Scope(consts, frozenset(params), {}, name)
    text, closing = "", 0
    for s in body:
        if s[0] == "set":
            text += f"(let {s[1]} {sexp(s[2], seqs, scope)} "; closing += 1
            scope = Scope(consts, scope.given | {s[1]}, {}, name)
        elif s[0] == "expr":
            text += sexp(s[1], seqs, scope) + ")" * closing
    return [" ".join(["def", name] + params + ["=", text])]


def definitions(spec_text):
    """The Ode 2.0 `.acc` constants and `spec fn`s as the `def` lines Reader.lean reads."""
    consts, fns, _ = ode.Parser(spec_text).file()
    out = []
    for name, e in consts.items():
        out.append(f"def {name} = " + sexp(e, {}, Scope(consts, frozenset())))
    for name, (params, body) in fns.items():
        out += definition_lines(name, params, body, {}, consts)
    return out


def sequences(spec):
    return {}


WORDS = lambda x: ("call", "words", [x])
KINDS = {"counter": (None, lambda x: ("call", "counter", [x]))}
BOUNDS = {}


def no_value(arg, why="is of the kind `any`"):
    def refuse(x): raise SystemExit(f"statement: the argument {arg} {why}: an expression cannot speak of it")
    return refuse


def with_number(e, var, k, name):
    """The expression with the number k for the name var. (The forms `by_kind` reads.)"""
    if e[0] == "name": return ("num", k) if e[1] == var else e
    if e[0] == "num": return e
    if e[0] == "bin": return ("bin", e[1], with_number(e[2], var, k, name), with_number(e[3], var, k, name))
    if e[0] == "call": return ("call", e[1], [with_number(a, var, k, name) for a in e[2]])
    if e[0] == "list": return ("list", [with_number(a, var, k, name) for a in e[1]])
    if e[0] == "index": return ("index", with_number(e[1], var, k, name), with_number(e[2], var, k, name))
    raise SystemExit(f"statement: the contract of {name}: an `ensures` of each of some values with an expression of this form is not read yet: {e!r}")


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


def kinds_of(c, name, layouts={}):
    """Arguments whose names stand for word runs (`N u32`) or word-pair counters (`counter`)."""
    kinds = {arg: KINDS[kind][1] for arg, kind in c["args"] if kind in KINDS}
    for arg, kind in c["args"]:
        m_u32 = re.fullmatch(r"(\d+) u32", kind)
        if m_u32:
            if int(m_u32.group(1)) < 1:
                raise SystemExit(f"statement: the contract of {name} has `{arg}: {kind}`, which holds no words")
            kinds[arg] = WORDS
    names = [arg for arg, _ in c["args"]]
    if len(set(names)) != len(names):
        raise SystemExit(f"statement: the contract of {name} has two arguments of one name")
    return kinds


def linear_expr(e, num_args, consts=None, _seen=()):
    """Parse a linear integer combination of number parameters (resolving non-shadowed integer constants):
    returns (const, {name: coeff}) or None."""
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


def contract_lines(c, name, seqs={}, consts=(), layouts={}, is_arm64=False):
    """A contract as the lines Reader.lean reads."""
    out = []
    laid = {}
    sizes = {arg: KINDS[kind][0] for arg, kind in c["args"] if kind in KINDS}
    kinds = kinds_of(c, name)
    names = [arg for arg, _ in c["args"]]
    tables = {}
    values = {}
    u32_runs = {arg: int(kind.split()[0]) for arg, kind in c["args"] if re.fullmatch(r"\d+ u32", kind)}
    packed = {}
    if tables and dict(c["args"]).get("n") != "number": raise SystemExit(f"statement: the contract of {name} has a table of inputs and no number n of their blocks")
    sizes.update({arg: 8 * count for arg, count in tables.items()})
    sizes.update({arg: 32 * count for arg, count in values.items()})
    sizes.update({arg: 4 * count for arg, count in u32_runs.items()})
    sizes.update({arg: None for arg in packed})
    sizes.update({arg: int(kind.split()[0]) for arg, kind in c["args"] if re.fullmatch(r"\d+ bytes", kind)})
    said = sorted({kind for arg, kind in c["args"] if arg in kinds})     # (for messages)
    # `returns r`, r no name of the specification's (LANGUAGE.md): the number returned is called r in `ensures` lines.
    r = c["returns"]
    result = c.get("result_name") or (r[1] if r is not None and r[0] == "name" and r[1] not in names and r[1] not in consts else None)
    # A run an `ensures` or `writes` speaks of is written. In the account in Lean the function may write it
    # and never reads it (unless `inout`), and nothing is said of what the run held before.
    # (An array of words may be promised in parts, which make up all of it: it counts once, at its first part.)
    leaf_written = [leaf["name"] for leaf in c["leaves"] if leaf["part"] is None or leaf["part"][0] == ("num", 0)]
    if len(set(leaf_written)) != len(leaf_written): raise SystemExit(f"statement: the contract of {name} has two `ensures` of one run: the verifier in Lean does not read that yet")
    arg_kind_map = dict(c["args"])
    for sp in c["spoils"]:
        if sp not in arg_kind_map or arg_kind_map[sp] in ("number", "any") or sp in packed or (
            arg_kind_map[sp] in KINDS and KINDS[arg_kind_map[sp]][0] is None
        ):
            raise SystemExit(f"statement: the contract of {name} has `writes {sp}`, which is not a writable buffer parameter")
    written = list(dict.fromkeys(leaf_written + list(c["spoils"])))
    # The postcondition says what is written, not who may read the old bytes.
    modes = c["ref_modes"]
    for arg, mode in modes.items():
        if mode in ("out", "mut") and arg not in written:
            raise SystemExit(
                f"statement: {name}: give the contents of `{mode}` parameter `{arg}` in `ensures {arg} == ...`"
            )
    # The word equations view a u64 as a counter. Its entry value is
    # still a number in one register, including in linear bounds.
    num_args = {arg for arg, kind in c['args'] if kind == 'number' or (arg in sizes and sizes[arg] is None)}
    given_map = {}
    for g in c["given"]:
        gn, gi, geach = g["name"], g["index"], g["each"]
        if gn in given_map:
            raise SystemExit(f"statement: the contract of {name} has two `requires {gn}[i] == ...` clauses")
        if dict(c["args"]).get(gn) != "cvs" or gn in written:
            raise SystemExit(f"statement: the contract of {name} has `requires {gn}[i] == ...` on an argument that is not a read-only `cvs`")
        if not (geach[0] == ("num", 0) and geach[1][0] == "bin" and geach[1][1] == "/"
                and geach[1][2][0] == "name" and geach[1][2][1] in num_args
                and geach[1][3][0] == "num" and geach[1][3][1] > 0):
            raise SystemExit(f"statement: the contract of {name} has a `requires {gn}[i] == ...` range the verifier in Lean does not read yet")
        if gi in names or gi in kinds:
            raise SystemExit(f"statement: the contract of {name}: `requires {gn}[{gi}] == ...` reuses an argument name")
        given_map[gn] = (geach[1][2][1], geach[1][3][1], g)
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
        elif arg in tables and arg not in written: out += [f"arg {arg} fixed {8 * tables[arg]}", f"lanes {arg} n"]
        elif arg in values and arg in written: out.append(f"arg {arg} out {32 * values[arg]}")
        elif kind == "cvs" and arg not in written:
            if arg not in given_map:
                raise SystemExit(f"statement: the contract of {name} has `cvs` argument {arg} without `requires {arg}[i] == ...`")
            len_arg, ch, _ = given_map[arg]
            out.append(f"arg {arg} valarray {len_arg} {ch} 32")
        # a run of words: read and written where an `ensures` speaks of it, only read where none does
        elif kind in KINDS and KINDS[kind][0] is not None:
            if arg in written: inout_args.add(arg)
            out.append(f"arg {arg} {'inout' if arg in written else 'fixed'} {KINDS[kind][0]}")
        # a record in memory: read and written where an `ensures` speaks of it, only read where none does
        elif arg in laid:
            if arg in written: inout_args.add(arg)
            out.append(f"arg {arg} {'inout' if arg in written else 'fixed'} {laid[arg][0]}")
        elif kind == "any" and arg not in written: out.append(f"arg {arg} number")
        else: raise SystemExit(f"statement: {name}: an argument of a kind the verifier in Lean does not read yet: {arg}: {kind}")
    for arg, kind in c["args"]:
        if kind in BOUNDS: out.append(f"below {arg} {BOUNDS[kind]}")
        # (what a layout asks of the numbers in a record is asked at entry of a record that is only read; of
        # one that is written it is part of what `ensures` says: `record_words`)
        if arg in laid and arg not in written: out += laid[arg][2]
    for what, more in c["needs"]:
        if not re.fullmatch(r"[a-z0-9]+", what): raise SystemExit(f"statement: the contract of {name} has a `needs` line the verifier in Lean does not read yet")
        if more is None: out.append(f"needs {what}")
        # `needs avx512 if plat == 5`: on the condition that an argument in a register is a number
        elif (more[0] == "bin" and more[1] == "==" and more[2][0] == "name" and more[2][1] in num_args
              and more[3][0] == "num" and 0 <= more[3][1] < 2 ** 64): out.append(f"needsif {what} {more[2][1]} {more[3][1]}")
        else: raise SystemExit(f"statement: the contract of {name} has a `needs` line with a condition the verifier in Lean does not read yet")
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

    for e in c["asks"]:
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
    for key in ("calls", "conditions"):
        if c[key]: raise SystemExit(f"statement: the contract of {name} has `{key}`, which the verifier in Lean does not read yet")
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
    # (An address is never hidden: the function reads or writes there, so it shows. The addresses a table holds
    # are numbers given and read as addresses: a table is never hidden. Of a run that is written nothing is
    # asked: what is read of it is taken as marked.)
    out_only = set(written) - inout_args
    for arg in c["trace"]:
        if arg not in names: raise SystemExit(f"statement: the contract of {name}: `trace depends on {arg}`, and {arg} is no argument")
    out += [f"hidden {arg}" for arg in addresses if arg not in c["trace"] and arg not in out_only and arg not in tables]
    out += [f"hidden {arg}" for arg in names if arg in num_args and arg not in c["trace"]]
    if [arg for arg in out_only if arg in c["trace"] and arg not in kinds]: raise SystemExit(f"statement: the contract of {name}: the trace depends on a run it writes: the verifier in Lean does not read that yet")
    def _free_names(e, bound=frozenset()):
        if not isinstance(e, tuple) or not e:
            return set()
        tag = e[0]
        if tag == "name":
            return set() if e[1] in bound else {e[1]}
        if tag == "let":
            return _free_names(e[2], bound) | _free_names(e[3], bound | {e[1]})
        if tag == "each":
            # ("each", body, var, lo, hi)
            return _free_names(e[3], bound) | _free_names(e[4], bound) | _free_names(e[1], bound | {e[2]})
        if tag == "the":
            # ("the", which, var, among, cond)
            return _free_names(e[3], bound) | _free_names(e[4], bound | {e[2]})
        if tag == "with":
            res = _free_names(e[1], bound)
            for k_e, v_e in e[2]:
                res |= _free_names(k_e, bound) | _free_names(v_e, bound)
            return res
        out_n = set()
        for x in e[1:]:
            if isinstance(x, tuple):
                out_n |= _free_names(x, bound)
            elif isinstance(x, list):
                for y in x:
                    out_n |= _free_names(y, bound)
        return out_n
    if r is not None and kinds and (_free_names(r) & set(kinds)):
        raise SystemExit(f"statement: the contract of {name} returns a number beside arguments of the kinds {', '.join(said)}: not read yet")
    # A name in an expression of the contract that is no argument's and is a constant of the specification is
    # that constant (as in a definition).
    scope = Scope(consts, frozenset(names) | frozenset(kinds))
    for g in c["given"]:
        out.append(f"valspec {g['name']} {g['index']} " + sexp(by_kind(g["expr"], kinds, name), seqs, scope.with_name(g["index"])))
    for te in c.get("trace_exprs", []):
        out.append("traceexpr " + sexp(te, seqs, scope))
    if c.get("result_dep") is not None:
        if result is None:
            raise SystemExit(f"statement: the contract of {name} has `result depends on`, which applies only to `returns NAME` with no expression")
        for arg in c["result_dep"]:
            if arg not in names:
                raise SystemExit(f"statement: the contract of {name}: `result depends on {arg}`, and {arg} is no argument")
        res_allow = set(c["trace"]) | set(c["result_dep"])
        res_hidden = [arg for arg in addresses if arg not in res_allow and arg not in out_only and arg not in tables]
        res_hidden += [arg for arg in names if arg in num_args and arg not in res_allow]
        out.append("resultdep" + (" " + " ".join(res_hidden) if res_hidden else ""))
    if result is not None: out.append(f"result {result}")
    elif r is not None: out.append("returns " + sexp(r, seqs, scope))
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
        out.append("postfact " + sexp_assert(pf, seqs, pf_scope))
    for leaf in c["leaves"]:
        if leaf["name"] in values and leaf["index"] is not None and leaf["cond"] is None and leaf["part"] is None:
            # `ensures NAME[i] = E for i in 0..N`, NAME being N chaining values: for each k from 0 to N - 1, the
            # 32 bytes of the value of number k (from byte 32 * k of the run on) are those of the words of E
            # with k for i. One line a value: `ensuresw NAME FIRST COUNT …`, a part of the run.
            count, var = values[leaf["name"]], leaf["index"]
            if leaf["each"] != (("num", 0), ("num", count)) or var in names or var in kinds:
                raise SystemExit(f"statement: the contract of {name} has an `ensures` of each of some values that is not of all of them, or counts by a name given before")
            for k in range(count):
                e = by_kind(with_number(leaf["expr"], var, k, name), kinds, name)
                out.append(f"ensuresw {leaf['name']} {32 * k} 32 " + sexp(("call", "bytes_of", [e]), seqs, scope))
            continue
        if leaf["index"] is not None or leaf["each"] is not None or leaf["cond"] is not None:
            raise SystemExit(f"statement: the contract of {name} has an `ensures` of a form the verifier in Lean does not read yet")
        if leaf["name"] in laid:
            # a whole record: its bytes are those of its fields' words, one field after another
            if leaf["part"] is not None: raise SystemExit(f"statement: the contract of {name} has an `ensures` of a part of a record, which the verifier in Lean does not read yet")
            # (the record said is had once, by a `let`: each field's words are then of that one value)
            kind = dict(c["args"])[leaf["name"]]
            whole = fresh("record", {arg for arg, _ in c["args"]})
            out.append(f"ensuresw {leaf['name']} (call bytes_of (let {whole} " + sexp(by_kind(leaf["expr"], kinds, name), seqs, scope) + " " +
                       sexp(record_words(kind, layouts[kind], ("name", whole), name), seqs, scope.with_name(whole)) + "))")
            continue
        if leaf["name"] in kinds:
            # a whole run of words: its bytes are those of the words said, the lowest byte of each first
            # (of a part of it: the bytes it begins at and how many it has come first)
            part = ""
            if leaf["part"] is not None:
                lo, hi = (bound[1] for bound in leaf["part"])
                part = f"{4 * lo} {4 * (hi - lo)} "
            out.append(f"ensuresw {leaf['name']} {part}" + sexp(("call", "bytes_of", [by_kind(leaf["expr"], kinds, name)]), seqs, scope))
            continue
        arg_kind = arg_kind_map.get(leaf["name"])
        if (leaf['part'] is None and leaf['expr'][:2] == ('call', 'bytes_of')
                and re.fullmatch(r'\d+ bytes', arg_kind or '')):
            # Explicit serialization of a word result uses the same word
            # rule as [N]u32, without changing a byte buffer's alignment.
            expr = by_kind(leaf['expr'], kinds, name) if kinds else leaf['expr']
            out.append(f"ensuresw {leaf['name']} " + sexp(expr, seqs, scope))
            continue
        if kinds: raise SystemExit(f"statement: the contract of {name} has an `ensures` of bytes beside arguments of the kinds {', '.join(said)}: not read yet")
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
        out.append(f"ensures {leaf['name']} {sexp(lo, seqs, scope)} {sexp(hi, seqs, scope)} {sexp(leaf['expr'], seqs, scope)}")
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


def called(obj, symbol):
    """The functions SYMBOL calls (or tail-jumps to), by name, in order of first mention."""
    if arm64(obj): return arm64_obj.called(obj, symbol)
    out = []
    for _, _, text in kdecode.read(obj, symbol, 0, 0)[0]:
        m = re.fullmatch(r"\.(?:call|jmp) (\S+)", text)
        if m and not m.group(1).startswith("0x") and m.group(1) not in out: out.append(m.group(1))
    return out


def ordered(functions, *, headers=()):
    """The functions [(object, symbol)], each after those it calls. A function called must be among them; a
    ring of calls is refused. (Only a help to whoever asks: the verifier refuses a call of a function it has
    not shown before, whatever the order here.)"""
    obj_of = {}
    for obj, symbol in functions:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.$]*", symbol): raise SystemExit(f"statement: a function's name that is no plain name: {symbol!r}")
        if symbol in obj_of or symbol in headers: raise SystemExit(f"statement: two functions are named {symbol}")
        obj_of[symbol] = obj
    calls = {symbol: called(obj, symbol) for obj, symbol in functions}
    out = []
    def visit(symbol, path):
        if symbol in path: raise SystemExit(f"statement: a ring of calls: {' -> '.join(path + [symbol])}")
        if symbol in out: return
        for name in calls[symbol]:
            if name == symbol or name in headers: continue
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


def pieces(functions, *, headers=()):
    """The read-only data of the object files in which a function to be shown takes an address:
    [(object, the boundary the data lies on, its bytes)], each file once, in the order of the functions (a
    function after those it calls). A file's number in the statement is its place in this list."""
    out, seen = [], set()
    for obj, symbol in ordered(functions, headers=headers):
        if arm64(obj): continue           # (no row of the AArch64 table takes an address in a file's data yet)
        rows, rodata = kdecode.read(obj, symbol, 0, 0)
        if takes_data(rows) and os.path.realpath(obj) not in seen:
            seen.add(os.path.realpath(obj))
            out.append((obj, kdecode.boundary(obj, symbol), bytes(rodata)))
    return out


def statement(spec_text, functions, *, headers=(), target=None):
    """The lines that say what is to be shown of the functions [(object, symbol)]: the read-only data of
    the object files, where a function takes an address there; each function's instructions and its
    contract, a function after those it calls; then the definitions."""
    out = []
    spec = ode.Spec(spec_text)
    seqs = sequences(spec)
    if len({arm64(obj) for obj, _ in functions}) > 1: raise SystemExit("statement: functions for x86-64 and for AArch64 in one statement")
    # Nothing of the specification is left out without a word: what the account in Lean has no meaning for is refused.
    # (A layout says nothing by itself: it is read where an argument of a function to be shown is of its kind.)
    for what, there in (("a lemma", spec.lemmas), ("a kind", spec.kinds)):
        if there: raise SystemExit(f"statement: the specification has {what} ({', '.join(map(str, list(there)[:3]))}), which the verifier in Lean does not read yet")
    # A function may read the read-only data of the program's object files. The statement gives each file's
    # bytes once, before the functions, with the boundary they lie on; what is shown holds wherever the
    # program is loaded (those bytes in memory, each file's at the address its instructions take).
    files = pieces(functions, headers=headers)
    number = {os.path.realpath(obj): k for k, (obj, _, _) in enumerate(files)}
    for _, align, rodata in files: out.append(f"piece {align} {rodata.hex().upper()}")
    # Before linking, an explicit interface may precede the code. When
    # only the runner calls these functions, it supplies the target.
    if target is not None and (target not in TABLES or any(arm64(p) != (target == 'arm64') for p, _ in functions)):
        raise ValueError('statement: machine differs from the selected target')
    if headers and not functions and target is None:
        raise ValueError('statement: declarations need a target')
    for symbol in headers:
        out.append(f'fn {symbol}')
        arm = arm64(functions[0][0]) if functions else target == 'arm64'
        if arm:
            out.append('machine arm64')
        out += contract_lines(spec.contracts[symbol], symbol, seqs, spec.consts, spec.layouts, is_arm64=arm)
    for obj, symbol in ordered(functions, headers=headers):
        out.append(f"fn {symbol}")
        if arm64(obj):
            # A function for AArch64: its machine, its instructions by the AArch64 table, its contract.
            out.append("machine arm64")
            for a, b, text, need in arm64_obj.read_with_needs(obj, symbol):
                out.append(f"i {a} {b} needs={need} {text}" if need else f"i {a} {b} {text}")
            if symbol not in spec.contracts: raise SystemExit(f"statement: no contract of {symbol} in the specification")
            out += contract_lines(spec.contracts[symbol], symbol, seqs, spec.consts, spec.layouts, is_arm64=True)
            continue
        rows, rodata = kdecode.read_with_needs(obj, symbol, 0, 0)
        # A function that takes an address in its file's data says which file's it is (before its instructions).
        if takes_data(rows): out.append(f"data {number[os.path.realpath(obj)]}")
        for a, b, text, need in rows:
            out.append(f"i {a} {b} needs={need} {text}" if need else f"i {a} {b} {text}")
        if symbol not in spec.contracts: raise SystemExit(f"statement: no contract of {symbol} in the specification")
        out += contract_lines(spec.contracts[symbol], symbol, seqs, spec.consts, spec.layouts, is_arm64=False)
    out += definitions(spec_text)
    return [one_line(l) for l in out]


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
