"""The canonical text of a contract, by the Accord report and nothing else.

A language model that had only the pages of the report wrote this program, on the 29th of December 2026. `test_paper.py` holds it against `accord id`, on
every contract here and on random ones. So the report says all that somebody has to know who makes IDs, and the tool does nothing that the report does not
say. Change it only as the report changes, and by what the report says.
"""
import re
from collections import defaultdict
from decimal import Decimal
from itertools import combinations, count


def canonical(source: str, hash52) -> str:
    # 1. Drop comments now; keep only definitions reached by the digest walk.
    pattern = r"//[^\r\n]*|[A-Za-z_][A-Za-z_0-9]*|0x[0-9A-Fa-f]+|[0-9]+|>>>|>>|<<|\.\.=|\.\.|->|[<>=!]=|[+*-]%|&&|\|\||\S"
    tokens, fresh, end = [], [], 0
    for m in re.finditer(pattern, source):
        if m[0].startswith("//"):
            continue
        tokens.append(m[0])
        fresh.append(bool(re.search(r"[\r\n]", source[end:m.start()])))
        end = m.end()
    tokens.append("")
    i = 0

    def peek():
        return tokens[i]

    def take():
        nonlocal i
        i += 1
        return tokens[i - 1]

    def eat(token):
        return peek() == token and bool(take())

    def close(value):
        take()  # Closing delimiter; the input is valid.
        return value

    def series(item):
        items = [item()]
        while eat(","):
            items.append(item())
        return items

    def parens(item):
        take()
        return close([] if peek() == ")" else series(item))

    def atom(t):
        if not t[0].isdigit():
            return "name", t
        return "num", int(t, 16) if t.startswith("0x") else int(Decimal(t))

    def bound():
        return close(expr()) if eat("(") else atom(take())

    # 2. Normalize bounds, slices, and comparisons as their syntax is read.
    zero = ("num", 0)
    levels = ("* *% / %", "+ - +% -%", "<< >> >>>", "&", "^", "|", "== != < <= > >=", "&&", "||")
    binary = {op: level for level, ops in enumerate(levels, 3) for op in ops.split()}

    def typ():
        if eat("["):
            size = close(None if peek() == "]" else expr())
            return "arraytype", size, typ()
        if eat("vartime"):
            return "vartime", typ()
        if eat("{"):
            name = close(take())
            return "refine", name, close(typ()), close(expr())
        t = take()
        if not eat("in"):
            return "type", t
        lo = zero if peek() in ("..", "..=") else bound()
        op = take()
        hi = None if peek() in (",", ")", "{", "|") else bound()
        if op == "..=" and hi and hi[0] == "num":
            op, hi = "..", ("num", hi[1] + 1)
        if hi == ("num", 2 ** int(t[1:])):
            hi = None
        return ("type", t) if (lo, op, hi) == (zero, "..", None) else ("range", t, lo, op, hi)

    def block():
        take()
        lets = []
        while eat("let"):
            name = take()
            t = typ() if eat(":") else None
            take()  # =
            lets.append((name, t, expr()))
            eat(";")
        return lets, close(expr())

    def primary():
        t = take()
        if t == "if":
            condition, yes = expr(), block()
            take()  # else
            return "if", condition, yes, ([], primary()) if peek() == "if" else block()
        if t == "(":
            return close(expr())
        if t == "old":
            take()
            return "old", close(take())
        if t == "[":
            value = expr()
            if eat("for"):
                name = close(take())
                lo = close(expr())
                return "for", value, name, lo, close(expr())
            return "list", close([value] + (series(expr) if eat(",") else []))
        if peek() == "(" and not fresh[i]:
            return "call", t, parens(expr)
        return atom(t)

    def operand():
        if peek() in ("!", "~"):
            return take(), operand()
        x = primary()
        while True:
            if peek() == "[" and not fresh[i]:
                take()
                lo = None if peek() == ".." else expr()
                if eat(".."):
                    hi = ("member", x, "len", None) if peek() == "]" else expr()
                    x = "slice", x, lo or zero, close(hi)
                else:
                    x = "index", x, close(lo)
            elif eat("."):
                field = take()
                arg = None if field == "len" else close(expr()) if eat("(") else None
                x = "member", x, field, arg
            elif eat("with"):
                take()
                x = "with", x, close(series(lambda: (close(expr()), expr())))
            else:
                return x

    def expr(limit=11):
        x = operand()
        while binary.get(peek(), 12) <= limit:
            op = take()
            y = expr(binary[op] - 1)
            x = ({" >": "<"}.get(" " + op, "<="), y, x) if op in (">", ">=") else (op, x, y)
        return x

    def param():
        mark = take() + " " if peek() in ("out", "mut") else ""
        return mark, close(take()), typ()

    definitions = {}
    while peek() in ("const", "spec"):
        if eat("const"):
            name = close(take())
            definitions[name] = close(typ()), expr()
        else:
            take()  # spec
            take()  # fn
            name = take()
            ps = close(parens(param))
            t = typ()
            measure = expr() if eat("decreases") else None
            definitions[name] = ps, t, measure, block()

    kind = take()
    params = parens(param) if kind == "contract" else []
    result = typ() if eat("->") else None
    positions = {name: j for j, (_, name, _) in enumerate(params)}

    # 2 (continued). Split outer conjunctions and expand disjoint clauses.
    def split(e):
        if e[0] == "&&":
            yield from split(e[1])
            yield from split(e[2])
        elif e != ("name", "true"):
            yield e

    clauses = defaultdict(list)
    take()  # {
    while not eat("}"):
        k = take()
        if k == "needs":
            clauses[k].extend(parens(take))
            continue
        items = parens(expr) if k == "stack" else series(expr) if k in ("requires", "ensures", "reveal") else [expr()]
        for item in items:
            for e in split(item) if k in ("requires", "ensures") else (item,):
                if k == "requires" and e[0] == "call" and e[1] in ("same_or_disjoint", "may_overlap"):
                    clauses[k].append((*e[:2], sorted(e[2], key=lambda a: positions[a[1]])))
                elif k == "requires" and e[:2] == ("call", "disjoint"):
                    *arrays, granule = e[2]
                    arrays.sort(key=lambda a: positions[a[1]])
                    clauses[k].extend(("call", "disjoint", [a, b, granule]) for a, b in combinations(arrays, 2))
                else:
                    clauses[k].append(e)

    # 4. Allocate local names in binding order, while writing Table 4 syntax.
    priority = {**binary, "!": 2, "~": 2, "if": 12}

    def printer(ref, arguments):
        def body(b, env, ids):
            lets, value = b
            lines = []
            for name, t, e in lets:
                annotation = ": " + show(t, env, ids) if t else ""
                text = show(e, env, ids)
                v = f"v{next(ids)}"
                lines.append(f"let {v}{annotation} = {text}")
                env = {**env, name: v}
            return lines + [show(value, env, ids)]

        def show(e, env, ids):
            tag, *a = e

            def s(child):
                return show(child, env, ids)

            def arg(child, limit, before=""):
                text = s(child)
                wrap = priority.get(child[0], 1) > limit or (child[0] == "with" and before in ("[", ".."))
                return f"({text})" if wrap else text

            if tag == "name":
                return env[a[0]] if a[0] in env else ref(a[0])
            if tag == "num":
                return str(Decimal(a[0]))
            if tag == "type":
                return a[0]
            if tag == "call":
                return ref(a[0]) + "(" + ", ".join(map(s, a[1])) + ")"
            if tag == "old":
                return "old(" + arguments.get(a[0], env.get(a[0], a[0])) + ")"
            if tag == "list":
                return "[" + ", ".join(map(s, a[0])) + "]"
            if tag == "for":
                value, name, lo, hi = a
                bounds = arg(lo, 12, "..") + ".." + s(hi)
                v = f"v{next(ids)}"
                return f"[{show(value, {**env, name: v}, ids)} for {v} in {bounds}]"
            if tag == "if":
                c, yes, no = a
                start = f"if {s(c)} {{ {'; '.join(body(yes, env, ids))} }} else "
                return start + (s(no[1]) if not no[0] and no[1][0] == "if" else "{ " + "; ".join(body(no, env, ids)) + " }")
            if tag in binary:
                p = binary[tag]
                return f"{arg(a[0], p - (p == 9))} {tag} {arg(a[1], p - 1)}"
            if tag in ("!", "~"):
                return tag + arg(a[0], 2)
            if tag == "vartime":
                return "vartime " + s(a[0])
            if tag == "arraytype":
                return "[" + (s(a[0]) if a[0] else "") + "]" + s(a[1])
            if tag == "range":
                t, lo, op, hi = a

                def b(x):
                    if x is None:
                        return ""
                    text = s(x)
                    return text if x[0] in ("num", "name") else f"({text})"

                return f"{t} in {b(lo)}{op}{b(hi)}"
            if tag == "refine":
                name, t, predicate = a
                text = s(t)
                v = f"v{next(ids)}"
                return f"{{ {v}: {text} | {show(predicate, {name: v}, ids)} }}"
            base = arg(a[0], 1, "[" if tag in ("index", "slice") else "")
            if tag == "index":
                return f"{base}[{s(a[1])}]"
            if tag == "slice":
                return f"{base}[{arg(a[1], 12, '..')}..{s(a[2])}]"
            if tag == "member":
                return base + "." + a[1] + (f"({s(a[2])})" if a[2] else "")
            return base + " with [" + ", ".join(f"{s(k)}: {s(v)}" for k, v in a[1]) + "]"

        return show, body

    def signature(ps, result_type, ref):
        arguments = {name: f"a{j}" for j, (_, name, _) in enumerate(ps)}
        show, body = printer(ref, arguments)
        env, fields = {}, []
        # UNCLEAR: Parameter types see preceding parameters; a result type gets its own v0.
        for mark, name, t in ps:
            fields.append(f"{mark}{arguments[name]}: {show(t, env, count())}")
            env[name] = arguments[name]
        suffix = " -> " + show(result_type, env, count()) if result_type else ""
        return "(" + ", ".join(fields) + ")" + suffix, env, show, body

    def definition(name, label, ref, digest=False):
        d = definitions[name]
        if len(d) == 2:
            show, _ = printer(ref, {})
            ids = count()
            t, e = (show(x, {}, ids) for x in d)
            return f"const:{t}={e}" if digest else f"const {label}: {t} = {e}"
        ps, t, measure, b = d
        sig, env, show, body = signature(ps, t, ref)
        ids = count()
        lines = [("spec:" if digest else "") + "spec fn " + label + sig]
        if measure:
            lines.append("    decreases " + show(measure, env, ids))
        return "\n".join(lines + ["{"] + ["    " + line for line in body(b, env, ids)] + ["}"])

    # 5. Sort and deduplicate rendered clauses, treating partial promises as a group.
    def contract_text(ref):
        sig, env, show, _ = signature(params, result, ref)
        head = "contract " + sig if kind == "contract" else "executable"
        if kind == "executable":
            env.update(stdin="stdin", stdout="stdout")
        elif result:
            env["result"] = "result"
        lines = [head + " {"]
        for k in ("requires", "ensures", "reveal", "needs", "decreases", "stack"):
            if k == "needs":
                if clauses[k]:
                    lines.append("    needs(" + ", ".join(sorted(set(clauses[k]))) + ")")
                continue
            rows = defaultdict(dict)
            for e in clauses[k]:
                text = show(e, env, count())
                if k == "ensures" and e[0] == "==" and e[1][0] == "slice" and e[1][1][0] == "name" and e[1][1][1] in positions:
                    _, base, lo, hi = e[1]
                    rows[env[base[1]]][text] = show(lo, env, count()), show(hi, env, count())
                else:
                    rows[text][text] = "", ""
            for key in sorted(rows):
                pending = rows[key]
                while pending:
                    ends = {hi for lo, hi in pending.values() if lo != hi}
                    ready = [text for text, (lo, _) in pending.items() if lo not in ends]
                    # UNCLEAR: For symbolic starts not ordered by adjoining endpoints, use their canonical spelling.
                    def start(text):
                        lo = pending[text][0]
                        return (0, len(lo), lo, text) if lo.isdecimal() else (1, 0, lo, text)

                    text = min(ready or pending, key=start)
                    del pending[text]
                    lines.append(f"    stack({text})" if k == "stack" else f"    {k} {text}")
        return "\n".join(lines + ["}"])

    # 3. Digest reachable definitions and take distinct digests in dependency order.
    keys, unique, active = {}, {}, set()

    def digest_ref(name):
        if name not in definitions:
            return name
        if name not in keys:
            if name in active:
                raise ValueError("mutually dependent definitions")
            active.add(name)
            group = "C" if len(definitions[name]) == 2 else "f"
            dependencies = set()

            def ref(other):
                if other == name and group == "f":
                    return "F_SELF"
                text = digest_ref(other)
                if other in keys:
                    dependencies.add(keys[other])
                return text

            key = group, hash52(definition(name, "F_SELF", ref, digest=True))
            unique.setdefault(key, (name, dependencies))
            keys[name] = key
            active.remove(name)
        group, digest = keys[name]
        return group.upper() + "_" + digest

    contract_text(digest_ref)
    labels, order = {}, []
    for group in ("C", "f"):
        pending = {key for key in unique if key[0] == group}
        for j in range(len(pending)):
            key = min(key for key in pending if not (unique[key][1] & pending))
            pending.remove(key)
            labels[key] = f"{group}{j}"
            order.append(key)

    def ref(name):
        return labels[keys[name]] if name in keys else name

    # 6. hash52 supplies the definition hashes; return the bytes to hash for the ID.
    blocks = [definition(unique[key][0], labels[key], ref) for key in order]
    return "\n\n".join(blocks + [contract_text(ref)]) + "\n"
