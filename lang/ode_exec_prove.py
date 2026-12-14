"""Producer-side deterministic `_start` prover and Bob's static Linux `b3stdin` entry builder.

Not relied on by Carol's verifiers (`odeverify --exec` and `ode-verify2 --exec` independently check
every proof record emitted here).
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

import ode
import ode_audit
import ode_canon
import ode_exec
import statement
import kdecode
import klin
import kprove
import varith
import table as isa_table
import asm as x86_asm
import obj as arm64_obj

# Import arm64/asm.py explicitly without colliding with core/asm.py.
import importlib.util as _ilu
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
    if not r[1]:
        return str(r[0])
    return str(r[0]) + " " + " ".join(str(x) for x in r[1])


def _row_to_lin(r):
    return klin.Lin([(j, a) for j, a in enumerate(r[1]) if a], r[0])


def _raw_to_row(raw):
    d, k = raw
    if not d:
        return (k, ())
    mx = max(d.keys())
    return (k, _trim(d.get(j, 0) for j in range(mx + 1)))


def _derive_refute(facts, extra):
    """Find a verified Farkas/Gomory refutation of `facts + extra`, formatted as `r`/`s`/`q` lines."""
    all_rows = list(facts) + list(extra)
    system = [_row_to_lin(r) for r in all_rows]
    # Check direct negative constant first.
    for r in all_rows:
        if not r[1] and r[0] < 0:
            return [f"r {r_fmt(r)}", "q"]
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
    step_lines = []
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
        step_lines.append(f"s {i} {a} {j} {b} {d}")
    if not sim or sim[-1][1] or sim[-1][0] >= 0:
        return None
    return [f"r {r_fmt(r)}" for r in starts] + step_lines + ["q"]


def _entail(facts, goal, items):
    if not goal[1] and goal[0] >= 0:
        return
    if goal in facts:
        return
    pf = _derive_refute(facts, [r_neg(goal)])
    if pf is None:
        raise RuntimeError(f"exec-prover: cannot prove linear goal {r_fmt(goal)} >= 0")
    items.extend(pf)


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


def _parse_sexp_tokens(text):
    return re.findall(r"\(|\)|[^\s()]+", text)


def _parse_sexp(text):
    toks = _parse_sexp_tokens(text)
    stack = [[]]
    for t in toks:
        if t == "(":
            stack.append([])
        elif t == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(t)
    return stack[0]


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


def _subst_simple_sexpr(sub, sexp_str):
    """Substitute `(name X)` inside a simple `(call ...)` S-expression string."""
    node = _parse_sexp(sexp_str)[0]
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


def _format_eplace(arm, pl):
    tbl = ARM_REGS if arm else X86_REGS
    lines = [
        f"eplace {pl['pc']} {pl['nvars']} {pl['sp_off']} "
        f"{'true' if pl['failed'] else 'false'} {'true' if pl['stdin_eof'] else 'false'}"
    ]
    if pl["keep"]:
        lines.append("ekeep " + " ".join(tbl[r] for r in pl["keep"]))
    for r, vid in pl["loop_vars"]:
        lines.append(f"eloop {tbl[r]} {vid}")
    for f in pl["facts"]:
        lines.append("efact " + r_fmt(f))
    lines.append("einpos " + r_fmt(pl["stdin_pos"]))
    lines.append("edec " + r_fmt(pl["decreases"]))
    if pl.get("stdout_run") is not None:
        ex, sz, row = pl["stdout_run"]
        lines.append(f"eout {sz} {ex} | {r_fmt(row)}")
    for sp in pl["spans"]:
        if sp[0] == "stdinSlice":
            _, off, st, ln = sp
            lines.append(f"espan_in {off} {r_fmt(st)} | {r_fmt(ln)}")
        else:
            _, off, sz, ex = sp
            lines.append(f"espan_sp {off} {sz} {ex}")
    return lines


def parse_callee_contracts_from_ocl(target, alias_ocl_pairs, carol_ocl_bytes):
    """Extract callee contract descriptors `{alias: {...}}` purely from canonical `.ocl` texts
    (no library `.o` code required — Bob can prove `_start` before Alice delivers code)."""
    arm = (target == "arm64")
    carol_text = carol_ocl_bytes.decode("utf-8")
    carol_defs_txt, _ = ode_exec._extract_carol_defs_ode2(carol_text)
    arg_regs_default = [0, 1, 2, 3, 4, 5, 6, 7] if arm else [7, 6, 2, 1, 8, 9]
    keeps_default = set(range(19, 30)) if arm else {3, 5, 12, 13, 14, 15}
    out = {}
    for idx, (alias, lib_ocl) in enumerate(alias_ocl_pairs):
        if isinstance(lib_ocl, bytes):
            lib_ocl = lib_ocl.decode("utf-8")
        def_map, priv_defs = ode_exec.match_spec_fns_to_carol(lib_ocl, carol_text, f"lib{idx}")
        blocks, _ = ode_exec._build_lib_ode2_chunks(lib_ocl, "", alias, {alias: alias}, def_map, priv_defs, idx)
        sp = ode.Spec(carol_defs_txt + "\n\n" + "\n\n".join(blocks))
        seqs = statement.sequences(sp)
        clines = statement.contract_lines(sp.contracts[alias], alias, seqs, sp.consts, sp.layouts, is_arm64=arm)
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
                sexps = _parse_sexp(rest)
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


def _parse_callee_contracts(target, lib_objs, carol_ocl_bytes):
    """Extract normalized callee contract descriptors `{alias: {...}}` directly from `statement.contract_lines`."""
    pairs = []
    for alias, o_bytes in lib_objs:
        elf = ode_audit.parse_elf64(o_bytes)
        pairs.append((alias, elf["by_name"][".ode.ocl"][0]["body"]))
    return parse_callee_contracts_from_ocl(target, pairs, carol_ocl_bytes)


def prove_start_elf(start_obj_bytes, target, spec_stack, spec_max_stdin, spec_out_sexpr, callees, places_by_pc):
    """Deterministically prove `_start` from its assembled `.o` bytes and loop-place descriptors.

    Returns the complete `for _start\\n...` proof section accepted by both `odeverify --exec` and
    `ode-verify2 --exec`.
    """
    arm = (target == "arm64")
    trows = isa_table.read(statement.TABLES[target])
    with tempfile.TemporaryDirectory(prefix="ode_prove_start_") as tmp:
        p_o = os.path.join(tmp, "start.o")
        with open(p_o, "wb") as f:
            f.write(start_obj_bytes)
        if arm:
            rows = arm64_obj.read_with_needs(p_o, "_start")
        else:
            elf = ode_audit.parse_elf64(start_obj_bytes)
            tsec = elf["by_name"][".text"][0]
            text = tsec["body"]
            relocs = kdecode.Named(kdecode.Elf(p_o))
            rows = []
            at = 0
            while at < len(text):
                n, ins, need = kdecode.decode_with_need(text, at, relocs, b"", 0, 0, 0, sym_size=len(text))
                rows.append((at, at + n, ins, need))
                at += n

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
        for sp in pl["spans"]:
            if sp[0] == "stdinSlice":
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
                _entail_eq(s["facts"], lrow, r_var(1), items)
                sub[nm] = "(name stdin)"
                sub_w[nm] = "(name stdin)"
                reads.append((off, lrow))
                all_b[nm] = (off, lrow)
            elif kind in ("bytesConst", "fixed"):
                off = r_sp_off(s["reg"][r])
                ex = next(sp[3] for sp in s["spans"] if sp[0] == "specBytes" and sp[1] == off and sp[2] == extra)
                if kind == "bytesConst":
                    sub[nm] = ex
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
            ex_new = _subst_simple_sexpr(sub, c["ensures"][0][3])
        else:
            ex_new = _subst_simple_sexpr(sub_w, c["ensuresW"][0][2])
        kept = [
            sp for sp in s["spans"]
            if sp[0] == "specBytes" and sp[1] >= s["sp_off"]
            and (sp[1] + sp[2] <= out_off or out_off + out_sz <= sp[1])
        ]
        s2 = copy_sym(s)
        s2["reg"] = {r: v for r, v in s["reg"].items() if r == RSP or r in c["keeps"]}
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
                s_rd["spans"] = [("stdinSlice", prev[1], prev[2], r_add(prev[3], kv))]
            else:
                off = r_as_const(rel)
                s_rd["spans"] = [("stdinSlice", off, s["stdin_pos"], kv)] if off is not None else []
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
                items.append("edead")
                items.extend(dead)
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
            vr, vf = step_val(bind, s2, rhs)
            if dst == "zf":
                s2["zf"] = vf
            elif dst == "cf":
                s2["cf"] = vf
            else:
                r = _reg_idx(arm, bind.get(dst, dst))
                if r == RSP:
                    s2["reg"][RSP] = vr
                    s2["sp_off"] = r_sp_off(vr)
                elif vr is not None:
                    s2["reg"][r] = vr
                else:
                    s2["reg"].pop(r, None)
        explore(active, s2, nxt)

    def explore(active, s, pc):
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
    for pc in sorted(places):
        out.extend(_format_eplace(arm, places[pc]))
    out.extend(items)
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------
# Bob's Static Linux `b3stdin` `_start` Builder (x86-64 and AArch64)
# ---------------------------------------------------------------------------

def build_b3stdin_start(target, b3_sym="blake3_one_chunk", hex_sym="hex64_nl"):
    """Assemble Bob's standalone zero-libc Linux `_start` for `b3stdin` (<= 1024 B Slice 1).

    Returns `(start_o_bytes, places_by_pc)`.
    """
    out_sexpr = "(call hex64_nl (call bytes_of (call b3_one_chunk (name stdin))))"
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


def build_b3stdin_executable(
    alice_o_bytes,
    bob_hex_o_bytes,
    carol_ocl_bytes,
    target,
    out_path=None,
    verifier="both",
    verify_bin=None,
    verify2_script=None,
):
    """End-to-end build: reuse Alice's `alice_blake3.o` + Bob's `bob_hex.o` (without re-proving
    them!), assemble & prove Bob's `_start`, link into a standalone static Linux ELF64 executable,
    and audit against Carol's raw `.ocl` bytes using `verifier` (`both` = Lean + Rust)."""
    lib_objs = [("blake3_one_chunk", alice_o_bytes), ("hex64_nl", bob_hex_o_bytes)]
    callees = _parse_callee_contracts(target, lib_objs, carol_ocl_bytes)
    start_o, places_by_pc = build_b3stdin_start(target, "blake3_one_chunk", "hex64_nl")
    out_sexpr = "(call hex64_nl (call bytes_of (call b3_one_chunk (name stdin))))"
    start_proof = prove_start_elf(
        start_o, target, 8192, 1024, out_sexpr, callees, places_by_pc
    )
    return ode_exec.link_executable(
        lib_objs, start_o, start_proof, carol_ocl_bytes, target,
        out_path=out_path, verifier=verifier,
        verify_bin=verify_bin, verify2_script=verify2_script,
    )
