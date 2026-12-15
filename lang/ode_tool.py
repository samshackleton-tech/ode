#!/usr/bin/env python3
"""ode_tool: compiler, prover, verifier runner, and performance/memory advisor for Ode.
Works on both x86-64 and AArch64. The audit front end binds the object and
contract to a statement and extracts the embedded evidence. Lean odeverify
and/or Rust ode-verify2 decide the verdict on those records.

Subcommands (run `ode <cmd> --help` or `python3 lang/ode_tool.py <cmd> --help` for full options):
    check      Compile, prove, and verify an `.ode` file (`--target`, `--fn`, `--store`).
    pack       Compile, prove, and emit a proof-carrying `.o` (`--out`, `--target`, `--c-abi`, `--verifier`).
    build-exec Build and dual-verify a standalone static Linux ELF64 executable (`--preset`, `--target`, `--out`).
    link-exec  Link pre-proved `_start` and proof-carrying `.o` libraries into a static ELF64 executable without re-proving.
    audit      Independently verify a library `.o` or static ELF64 executable without source (`--contract`, `--verifier`).
    advise     Inspect lowering and performance, or inspect an object and its embedded proof (`--line`).
    compare    Compare pipeline estimates across two `.ode` implementations.
    canon      Print canonical `.ocl` contract text and 52-char BLAKE3 contract ID.
    hash       Print the 52-char BLAKE3 source digest of an `.ode` module (for `use alias = "..."`).
    refute     Search for concrete counterexamples to a failing contract obligation.
    spec-test  Execute a contract specification on concrete JSON arguments.
"""
import argparse, json, os, re, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "advice"), os.path.join(ROOT, "proof-core"),
          os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "arm64"), os.path.join(ROOT, "core")):
    if d not in sys.path:
        sys.path.insert(0, d)

ARG_REGS_X86 = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
ARG_REGS_ARM = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
# Exact variable numbering matching proof-core/Machine.lean (note AArch64: sp is 4, x4 is 31).
REG_NAMES_X86 = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
                 "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
REG_NAMES_ARM = ["x0", "x1", "x2", "x3", "sp", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15",
                 "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29", "x30", "x4"]
CALLEE_SAVED_X86 = {"rbx", "rbp", "r12", "r13", "r14", "r15"}
CALLEE_SAVED_ARM = {f"x{i}" for i in range(19, 31)}
M64 = 1 << 64


def compile_source(src_path, fn_names=None, target=None, stores=(), parsed=None):
    """Compile the requested functions and the local callees needed to run them."""
    import odec, ode_unified, ode_audit
    text = odec.read_source(src_path)
    src_lines_raw = text.splitlines()
    if parsed is None:
        parsed = ode_unified.parse_unified(text, src_path, stores=stores, target=target)
    arch, _, _, fns = odec.source(text, src_path, target=target, stores=stores, parsed=parsed)
    names = {symbol: name for name, symbol, _, _ in fns}
    want = list(fn_names) if fn_names else [name for name, _, _, _ in fns]
    requested = len(want)
    if not want:
        raise ValueError(f"{src_path}: source contains no `fn` definitions")
    use_target = target or arch
    compiled = []
    for name in want:
        inf = odec.compile_info(src_path, name, target=use_target, stores=stores, parsed=parsed)
        if parsed is not None:
            rec_n = parsed["fns_by_name"].get(name)
            impl_n = ode_unified._select_impl(rec_n, use_target, src_path) if rec_n else None
            if impl_n and impl_n.get("hl_meta"):
                hm = impl_n["hl_meta"]
                inf["hl_meta"] = hm
                lnos = hm.get("line_nos") or ()
                first_l = impl_n.get("first_line", 1)
                for row in inf.get("line_map") or ():
                    aidx = row["line"] - first_l
                    if 0 <= aidx < len(lnos):
                        hl_lno = lnos[aidx]
                        row["line"] = hl_lno
                        if 1 <= hl_lno <= len(src_lines_raw):
                            row["hl_src"] = src_lines_raw[hl_lno - 1].rstrip()
        compiled.append(inf)
        if fn_names:
            for sym in ode_audit._called_symbols(inf['elf']):
                if sym in names and names[sym] not in want:
                    want.append(names[sym])
    # The last requested function remains the focus for advice. The statement
    # builder orders dependencies for proof independently of selection order.
    return arch, compiled[requested:] + compiled[:requested]


def _fmt_const(n):
    """Format large 2^64-adjacent integers cleanly for human/AI readers."""
    if n == M64: return "2^64"
    if n == M64 - 1: return "2^64 - 1"
    if n == -M64: return "-2^64"
    if n == -(M64 - 1): return "-(2^64 - 1)"
    if abs(n - M64) <= 65536: return f"2^64 {'+' if n > M64 else '-'} {abs(n - M64)}"
    if abs(n + M64) <= 65536: return f"-2^64 {'+' if n > -M64 else '-'} {abs(n + M64)}"
    return str(n)


def _cget(contract, key, default=None):
    """Read field `key` from a parsed contract (dict or object), or return `default`."""
    if contract is None:
        return default
    if isinstance(contract, dict):
        return contract.get(key, default)
    return getattr(contract, key, default)


def _var_labels(target, info=None, contract=None):
    """Map variable index i -> readable label like `rdx(len)` or `v17`."""
    base = REG_NAMES_ARM if target == "arm64" else REG_NAMES_X86
    arg_regs = ARG_REGS_ARM if target == "arm64" else ARG_REGS_X86
    param_by_reg = {}
    if contract is not None:
        calling = _cget(contract, "calling")
        if calling and calling.get("in"):
            for pname, rname in calling["in"].items():
                param_by_reg[rname] = pname
        else:
            for idx, (pname, _) in enumerate(_cget(contract, "args") or ()):
                if idx < len(arg_regs):
                    param_by_reg[arg_regs[idx]] = pname
    alias_by_reg = {}
    if info and info.get("regs"):
        for alias, reg in info["regs"].items():
            alias_by_reg.setdefault(reg, alias)
    if info and isinstance(info.get("hl_meta"), dict):
        for vnm, _role, vloc, _note in info["hl_meta"].get("var_map") or ():
            if vloc and not vloc.startswith("["):
                alias_by_reg.setdefault(vloc, vnm)
    labels = []
    for r in base:
        tag = param_by_reg.get(r) or alias_by_reg.get(r)
        labels.append(f"{r}({tag})" if tag and tag != r else r)
    labels.append("rodata")
    return labels


def _infer_anon_var_bounds(facts, base_len):
    """Infer readable bounds tags like `v69 (byte 0..255)` for anonymous symbolic variables from `facts`."""
    lo, hi = {}, {}
    for row in facts:
        if not row:
            continue
        c = row[0]
        nz = [(i, a) for i, a in enumerate(row[1:]) if a != 0]
        if len(nz) != 1:
            continue
        idx, a = nz[0]
        if idx < base_len:
            continue
        if a == 1:
            lo[idx] = max(lo.get(idx, -10**30), -c)
        elif a == -1:
            hi[idx] = min(hi.get(idx, 10**30), c)
    tags = {}
    for idx in set(lo) & set(hi):
        l, h = lo[idx], hi[idx]
        if l == 0 and h == 1:
            tags[idx] = f"v{idx} (bit 0..1)"
        elif l == 0 and h == 255:
            tags[idx] = f"v{idx} (byte 0..255)"
        elif l == 0 and h == 65535:
            tags[idx] = f"v{idx} (u16 0..65535)"
        elif l == 0 and h == (1 << 32) - 1:
            tags[idx] = f"v{idx} (u32 0..2^32-1)"
        elif 0 <= l <= h <= 1000000:
            tags[idx] = f"v{idx} ({l}..{h})"
    return tags


def _spec_body_lines(spec_text):
    """Keep comparisons inside their own spec function, including nested branches."""
    name = None
    depth = 0
    for line in spec_text.splitlines():
        s = line.split("//", 1)[0].strip()
        if not s:
            continue
        if name is None:
            decl = re.match(r"spec\s+fn\s+(\w+)\s*\(", s)
            if not decl:
                continue
            name = decl[1]
        yield name, s
        depth += s.count("{") - s.count("}")
        if depth == 0 and "}" in s:
            name = None


def _reachable_defs_for_contract(spec_text, contract):
    """Find spec functions that the contract uses, directly or through other calls."""
    if not spec_text or contract is None:
        return None
    def_bodies = {}
    for name, s in _spec_body_lines(spec_text):
        def_bodies.setdefault(name, []).append(s)
    if not def_bodies:
        return None
    seeds = set()
    def _collect_names(expr):
        if expr is None:
            return
        if isinstance(expr, str):
            for tok in re.findall(r"\b[A-Za-z_]\w*\b", expr):
                if tok in def_bodies:
                    seeds.add(tok)
        elif isinstance(expr, (list, tuple)):
            for x in expr:
                _collect_names(x)
        elif isinstance(expr, dict):
            for x in expr.values():
                _collect_names(x)
    for k in ("returns", "ensures", "requires", "leaves"):
        _collect_names(_cget(contract, k))
    if not seeds:
        return None
    reach = set(seeds)
    stack = list(seeds)
    while stack:
        d = stack.pop()
        txt = " ".join(def_bodies.get(d, []))
        for tok in re.findall(r"\b[A-Za-z_]\w*\b", txt):
            if tok in def_bodies and tok not in reach:
                reach.add(tok)
                stack.append(tok)
    return reach


def _matching_spec_comparisons(spec_text, raw_goals, contract=None, goal_vars=None):
    """Find up to 3 comparisons against the goal constant in reachable spec functions.
    When `goal_vars` is passed, require variable-name overlap so
    other spec conditions sharing only a bare constant are omitted."""
    if not spec_text or not raw_goals:
        return []
    reachable = _reachable_defs_for_contract(spec_text, contract)
    unit_consts = set()
    multi_consts = set()
    filter_vars = goal_vars is not None
    gvars = {v for v in (goal_vars or ()) if v and not re.fullmatch(r"v\d+", v)}
    if filter_vars and not gvars:
        return []
    for row in raw_goals:
        if not row:
            continue
        nz = [a for a in row[1:] if a != 0]
        if len(nz) == 1 and abs(nz[0]) == 1:
            unit_consts.add(abs(row[0]))
        elif filter_vars and len(nz) >= 2 and abs(row[0]) > 0:
            multi_consts.add(abs(row[0]))
    consts = unit_consts | multi_consts
    if not consts:
        return []
    # Resolve `const NAME: u64 = INT` declarations so comparisons like `op == OP_EXIT`
    # match goal constant `149` even when the spec uses symbolic constants.
    val_to_consts = {}
    for raw_line in spec_text.splitlines():
        s = raw_line.split("//")[0].strip()
        cm = re.match(r"^const\s+([A-Za-z_]\w*)\s*:\s*\w+\s*=\s*(0x[0-9A-Fa-f]+|\d+)\b", s)
        if cm:
            try:
                val_to_consts.setdefault(int(cm.group(2), 0), []).append(cm.group(1))
            except ValueError:
                pass
    normal_matches = []
    table_matches = []
    for cur_def, s in _spec_body_lines(spec_text):
        if reachable is not None and cur_def not in reachable:
            continue
        for k in sorted(consts):
            tokens = [str(k)] + val_to_consts.get(k, [])
            hit_tok = None
            hit_m = None
            for tok in tokens:
                if filter_vars:
                    # Require one of `gvars` to be an actual operand of the comparison with `tok`
                    # (never match a different variable's comparison on the same line).
                    for gv in sorted(gvars):
                        # Guard both ends against surrounding arithmetic/member operators so
                        # `x + nw == 0` or `nw <= 0 + k` does not falsely match `nw == 0` / `nw <= 0`.
                        pat_op = (
                            rf"\b{re.escape(gv)}\b\s*(?:==|!=|<=|>=|<|>)\s*{re.escape(tok)}\b"
                            rf"|\b{re.escape(tok)}\b\s*(?:==|!=|<=|>=|<|>)\s*\b{re.escape(gv)}\b"
                        )
                        for m_cmp in re.finditer(pat_op, s):
                            lhs_pre = s[:m_cmp.start()].rstrip()
                            rhs_post = s[m_cmp.end():].lstrip()
                            if (lhs_pre and lhs_pre[-1] in "+-*/%&|^.[") or (rhs_post and rhs_post[0] in "+-*/%&|^.["):
                                continue
                            hit_tok = tok
                            hit_m = m_cmp
                            break
                        if hit_tok is not None:
                            break
                    if hit_tok is None and k in multi_consts and len(gvars) >= 2:
                        m_mc = re.search(rf"(?:==|!=|<=|>=|<|>)\s*{re.escape(tok)}\b|\b{re.escape(tok)}\b\s*(?:==|!=|<=|>=|<|>)", s)
                        if m_mc:
                            s_toks = set(re.findall(r"\b[A-Za-z_]\w*\b", s))
                            if len(s_toks & gvars) >= 2:
                                hit_tok = tok
                                hit_m = m_mc
                    if hit_tok is not None:
                        break
                else:
                    m_cmp = re.search(rf"(?:==|!=|<=|>=|<|>)\s*{re.escape(tok)}\b|\b{re.escape(tok)}\s*(?:==|!=|<=|>=|<|>)", s)
                    if m_cmp:
                        hit_tok = tok
                        hit_m = m_cmp
                        break
            if hit_tok is not None:
                note = f"  ({hit_tok} = {k})" if hit_tok != str(k) else ""
                if len(s) <= 110:
                    disp = s
                elif hit_m.end() <= 107:
                    disp = s[:107] + "..."
                else:
                    win_lo = max(0, hit_m.start() - 50)
                    win_hi = min(len(s), win_lo + 104)
                    disp = ("..." if win_lo > 0 else "") + s[win_lo:win_hi] + ("..." if win_hi < len(s) else "")
                entry = f"spec fn {cur_def}: {disp}{note}"
                # Demote dense single-line lookup-table decision trees (>= 6 `if ` on one line)
                # behind normal control-flow branches so real spec guards are not drowned out.
                bucket = table_matches if len(re.findall(r"\bif\s+", s)) >= 6 else normal_matches
                if entry not in bucket:
                    bucket.append(entry)
                break
    return (normal_matches + table_matches)[:3]


def format_inequality(nums, labels):
    """Format a verifier row `[c, a0, a1, ...]` representing `c + sum a_i*v_i >= 0` cleanly."""
    if not nums:
        return "0 >= 0"
    c = nums[0]
    pos, neg = [], []
    for i, a in enumerate(nums[1:]):
        if a == 0:
            continue
        name = labels[i] if i < len(labels) else f"v{i}"
        term = name if abs(a) == 1 else f"{abs(a)}*{name}"
        (pos if a > 0 else neg).append(term)
    if not pos and not neg:
        return f"{_fmt_const(c)} >= 0"
    if pos and neg and c == 0:
        return f"{' + '.join(pos)} >= {' + '.join(neg)}"
    if neg and not pos:
        return f"{' + '.join(neg)} <= {_fmt_const(c)}"
    if pos and not neg:
        return f"{' + '.join(pos)} >= {_fmt_const(-c)}"
    lhs = " + ".join(pos)
    rhs_terms = list(neg)
    if c > 0:
        lhs = f"{lhs} + {_fmt_const(c)}"
    elif c < 0:
        rhs_terms.append(_fmt_const(-c))
    return f"{lhs} >= {' + '.join(rhs_terms)}"


def _parse_sparse_row_tokens(toks):
    if not toks:
        return None
    try:
        k = int(toks[0])
        terms = []
        top = -1
        for tok in toks[1:]:
            i_s, c_s = tok.split(":")
            idx, c = int(i_s), int(c_s)
            if idx < 0:
                return None
            if c:
                terms.append((idx, c))
                if idx > top:
                    top = idx
        nums = [k] + [0] * (top + 1)
        for idx, c in terms:
            nums[idx + 1] = c
        return nums
    except ValueError:
        return None


def _short_var_name(lbl):
    m = re.search(r"\(([^)]+)\)", lbl)
    return m.group(1) if m else lbl


def _fmt_lin_expr(nums, labels):
    """Format a linear row `[k, c0, c1, ...]` as a readable expression `c0*v0 + c1*v1 + k`."""
    if not nums:
        return "0"
    k = nums[0]
    parts = []
    for i, c in enumerate(nums[1:]):
        if c == 0:
            continue
        nm = _short_var_name(labels[i]) if i < len(labels) else f"v{i}"
        if not parts:
            if c == 1:
                parts.append(nm)
            elif c == -1:
                parts.append(f"-{nm}")
            else:
                parts.append(f"{c}*{nm}")
        else:
            sign = " + " if c > 0 else " - "
            ac = abs(c)
            parts.append(f"{sign}{nm}" if ac == 1 else f"{sign}{ac}*{nm}")
    if not parts:
        return str(k)
    if k > 0:
        parts.append(f" + {k}")
    elif k < 0:
        parts.append(f" - {-k}")
    return "".join(parts)


def _format_var_origins(vo_lines, labels, pretty_names=None):
    """Format `vo <idx> <kind> ...` provenance lines from `odeprove --locate` into readable strings."""
    out = []
    seen = set()
    pnames = pretty_names or {}
    for ln in vo_lines:
        body = ln[3:].strip()
        parts = body.split(None, 2)
        if len(parts) < 3:
            continue
        try:
            vidx = int(parts[0])
        except ValueError:
            continue
        if vidx in seen:
            continue
        kind, rest = parts[1], parts[2]
        desc = None
        if kind in ("xor", "and", "or"):
            op_sym = {"xor": "^", "and": "&", "or": "|"}[kind]
            sides = rest.split(" | ", 1)
            if len(sides) == 2:
                rx = _parse_sparse_row_tokens(sides[0].split())
                ry = _parse_sparse_row_tokens(sides[1].split())
                if rx is not None and ry is not None:
                    desc = f"({_fmt_lin_expr(rx, labels)}) {op_sym} ({_fmt_lin_expr(ry, labels)})"
        elif kind in ("div", "mod"):
            op_sym = "/" if kind == "div" else "%"
            sides = rest.split(" | ", 1)
            if len(sides) == 2:
                rx = _parse_sparse_row_tokens(sides[1].split())
                if rx is not None:
                    desc = f"({_fmt_lin_expr(rx, labels)}) {op_sym} {sides[0].strip()}"
        elif kind == "byte":
            sides = rest.split(" | ", 1)
            if len(sides) == 2:
                try:
                    rb = int(sides[0].strip())
                except ValueError:
                    rb = -1
                roff = _parse_sparse_row_tokens(sides[1].split())
                if roff is not None:
                    bnm = _short_var_name(labels[rb]) if 0 <= rb < len(labels) else f"buf{rb}"
                    desc = f"{bnm}[{_fmt_lin_expr(roff, labels)}]"
        elif kind == "load64":
            toks = rest.split()
            if len(toks) == 2:
                try:
                    rb, off_c = int(toks[0]), int(toks[1])
                    bnm = _short_var_name(labels[rb]) if 0 <= rb < len(labels) else f"buf{rb}"
                    desc = f"{bnm}.u64({off_c})"
                except ValueError:
                    pass
        elif kind == "call":
            fn_nm = rest.strip()
            fn_nm = pnames.get(fn_nm, fn_nm)
            desc = f"{fn_nm}(...)"
        elif kind == "word32":
            desc = f"u32 word term #{rest.strip()}"
        if desc is not None:
            seen.add(vidx)
            out.append(f"v{vidx} = {desc}")
    return out


def parse_arithmetic_need(reason, target, info=None, contract=None):
    """Parse `need entail` / `need know` rows into structured readable goals and relevant facts."""
    raw_lines = reason.strip().splitlines()
    if not raw_lines or not raw_lines[0].startswith("need "):
        return None
    kind = raw_lines[0][5:].strip()
    facts, goals, vo_lines = [], [], []
    for l in raw_lines[1:]:
        if l.startswith("vo "):
            vo_lines.append(l)
            continue
        parts = l.split()
        if len(parts) >= 2 and parts[0] in ("f", "g"):
            try:
                nums = [int(x) for x in parts[1:]]
            except ValueError:
                continue
            (facts if parts[0] == "f" else goals).append(nums)
        elif len(parts) >= 2 and parts[0] in ("fs", "gs"):
            nums = _parse_sparse_row_tokens(parts[1:])
            if nums is None:
                continue
            (facts if parts[0] == "fs" else goals).append(nums)
    if not facts and not goals:
        return None
    labels = _var_labels(target, info, contract)
    anon_tags = _infer_anon_var_bounds(facts, len(labels))
    max_idx = max([len(labels) - 1] + list(anon_tags.keys()))
    goal_labels = [
        labels[i] if i < len(labels) else anon_tags.get(i, f"v{i}")
        for i in range(max_idx + 1)
    ]
    goal_vars = set()
    for g in goals:
        for i, a in enumerate(g[1:]):
            if a != 0:
                goal_vars.add(i)
    fmt_goals = [format_inequality(g, goal_labels) for g in goals[:4]]
    scored = []
    for f in facts:
        fvars = {i for i, a in enumerate(f[1:]) if a != 0}
        overlap = len(fvars & goal_vars) if goal_vars else 1
        if overlap > 0:
            scored.append((-overlap, len(fvars), format_inequality(f, labels)))
    scored.sort()
    seen, rel_facts = set(), []
    for _, _, txt in scored:
        if txt not in seen:
            seen.add(txt)
            rel_facts.append(txt)
        if len(rel_facts) >= 6:
            break
    pretty_names = (info or {}).get("pretty_names") if isinstance(info, dict) else None
    origins = _format_var_origins(vo_lines, labels, pretty_names=pretty_names)
    return {
        "kind": kind, "goals": fmt_goals, "raw_goals": goals[:4],
        "relevant_facts": rel_facts, "total_facts": len(facts),
        "var_origins": origins,
    }


def _held_calls(reason, target, info, contract):
    """Render the diagnostic replay, not a guess based on the source expression."""
    if not reason.startswith('need held\n'):
        return None
    labels = _var_labels(target, None, contract)  # entry values, not later register owners

    def argument(m):
        nums = _parse_sparse_row_tokens(m[1].split())
        return _fmt_lin_expr(nums, labels) if nums is not None else m[0]

    def render(s):
        return _demangle_module_names(re.sub(r'\[([-0-9: ]+)\]', argument, s), info)

    lines = reason.splitlines()
    needed = next((render(s[7:]) for s in lines if s.startswith('wanted ')), None)
    if needed is None:
        return None
    held = [render(s.split(' ', 2)[2]) for s in lines if re.match(r'^held \d+ ', s)]
    return {'needed': needed, 'held': held}


def _place_context(info, row):
    """The nearest lexical proof boundary, not facts inferred from nearby text."""
    meta = (info or {}).get('hl_meta') or {}
    site = meta.get('place_at', {}).get((row or {}).get('lowered_index'))
    if not site:
        return None
    group, idx = site
    rec = meta[group][idx]
    return dict(kind=rec.get('kind', 'join'), line=rec['line'],
                facts=rec['place_facts'], writes=rec['writes'], decreases=rec.get('decreases'))


def _place_lines(place):
    if not place:
        return []
    lines = [f"  lowered clauses at {place['kind']} line {place['line']}:"]
    grouped = {}
    for origin, clause in place['facts']:
        label = {'maintains': 'invariant', 'type_bound': 'type', 'for_bound': 'loop bound'}.get(origin, origin)
        grouped.setdefault(label, []).append(clause)
    if place['writes']:
        grouped['output'] = place['writes']
    if place['decreases']:
        grouped['decreases'] = [place['decreases']]
    for label, clauses in grouped.items():
        lines.append(f"    {label}: {', '.join(clauses)}")
    return lines if grouped else lines + ['    no explicit facts or output prefix']


def parse_spec_need(reason):
    """Parse structured `need spec` metadata (`m goal ...` and `d ...`) emitted by `odeprove`."""
    raw_lines = reason.strip().splitlines()
    if not raw_lines or not raw_lines[0].startswith("need spec"):
        return None
    goal_desc = None
    calls_by_fn = {}
    for l in raw_lines[1:]:
        parts = l.split()
        if len(parts) >= 4 and parts[0] == "m" and parts[1] == "goal":
            if parts[2] == "value":
                goal_desc = f"`{parts[3]}(...) == <computed value>`"
            elif parts[2] == "same" and len(parts) >= 6:
                goal_desc = f"`{parts[3]}(...) == {parts[5]}(...)`"
        elif len(parts) >= 7 and parts[0] == "d":
            fn_nm = parts[2]
            has_val = parts[4] == "1"
            ent = calls_by_fn.setdefault(fn_nm, [0, 0])
            ent[1 if has_val else 0] += 1
    if goal_desc is None and not calls_by_fn:
        return None
    return {"header": raw_lines[0], "goal": goal_desc, "calls_by_fn": calls_by_fn}


def _search_reply(event):
    reply = event['reply']
    if 'reason' in event:
        return f"{reply}: {event['reason']}"
    goal = event.get('goal', '')
    if goal.startswith('m goal '):
        spec = parse_spec_need('need spec\n' + goal)
        if spec and spec['goal']:
            return f"{reply}: {spec['goal']}"
    if goal.startswith(('g ', 'gs ')):
        terms = goal.split()[1:]
        row = _parse_sparse_row_tokens(terms) if goal.startswith('gs ') else list(map(int, terms))
        if row and reply in ('need compare', 'need below'):
            return f"{reply}: {_fmt_lin_expr(row, [])} versus 0"
        if row and reply in ('need entail', 'need same'):
            return f"{reply}: {format_inequality(row, [])}"
    return reply


def format_search(search, selected=None):
    """Summarize all attempts. Detail the selected function and the busiest
    sessions by query count and by arithmetic charge, which need not agree."""
    from collections import Counter
    lines = ['Proof search, not verification. Units are arithmetic charges, including memoized costs.',
             '  search    trim       units   quick/full sessions   function']
    if not search:
        return 'No proof search recorded.'
    attempts = []
    for sym, part in search.items():
        name = part.get('function', sym)
        label = name if name == sym or sym.startswith('ode_') else f'{name} ({sym})'
        if part['role'] == 'diagnostic':
            label += ' [secondary diagnostic only]'
        if part['source'] != 'search':
            lines.append(f"       0       0           0           -             {label}: {part['source']}")
            continue
        sessions = part['attempts']
        queries = sum(t['queries'] for t in sessions)
        trim = sum(t['trim_queries'] for t in sessions)
        units = sum(t['solver_units'] for t in sessions)
        quick = sum(t['effort'] == 'quick' for t in sessions)
        lines.append(f'{queries-trim:8} {trim:7} {units:11} {quick:9}/{len(sessions)-quick:<12} {label}')
        for n, attempt in enumerate(sessions, 1):
            attempts.append((label, n, attempt, name == selected or len(search) == 1))
    if attempts:
        peaks = {max(range(len(attempts)), key=lambda i: attempts[i][2][key])
                 for key in ('queries', 'solver_units')}
        lines.append('Selected and peak sessions. Each query names the last item of its proposed prefix.')
    for index, (label, n, attempt, explicit) in enumerate(attempts):
        if not explicit and index not in peaks:
            continue
        events = attempt['events']
        count = len(events) - attempt['trim_queries']
        lines.append(f"  {label} #{n} {attempt['effort']}: {count} search + {attempt['trim_queries']} trim queries; "
                     f"{attempt['solver_units']} arithmetic units")
        if attempt['limit']:
            lines.append(f"    Stopped at {attempt['limit']}")
        if attempt['trim_limit']:
            lines.append(f"    Trimming stopped at {attempt['trim_limit']}; kept the candidate")
        if not count:
            continue
        kinds = Counter(e['reply'] for e in events[:count])
        lines.append('    Replies before trimming: ' + ', '.join(f'{k} × {c}' for k, c in kinds.most_common()))
        shapes = Counter(_search_reply(e) for e in events[:count]
                         if e.get('goal', '').startswith('m goal '))
        if shapes:
            shape, repeats = shapes.most_common(1)[0]
            if repeats > 1:
                lines.append(f'    Repeated pattern: {shape} × {repeats} (arguments may differ)')
        cuts = [i+1 for i, e in enumerate(events[:count]) if e['end'] == 't split']
        if cuts:
            lines.append('    Prefixes ending at a proof split: ' + ', '.join(map(str, cuts)))
        # JSON retains all queries. The interval after a reply may include backtracking.
        peak = max(range(count), key=lambda i: events[i]['units_after'])
        show = range(count) if count <= 8 else sorted({peak, count - 1})
        for i in show:
            e = events[i]
            units = f"; {e['units_after']} units after" if e['units_after'] else ''
            noun = 'item' if e['items'] == 1 else 'items'
            lines.append(f"    #{i+1}  {e['items']} {noun}, {e['end']} -> {_search_reply(e)}{units}")
    return '\n'.join(lines)


def _local_frame_bytes(info):
    """Return lowered local stack usage in bytes (High-Level `local_stack` or assembly `frame.size`)."""
    if not info:
        return 0
    hl = info.get("hl_meta")
    if isinstance(hl, dict) and hl.get("local_stack"):
        return hl["local_stack"]
    return info["frame"]["size"] if info.get("frame") else 0


def _fn_has_join(info):
    """Return True if this function lowers any `join` (a `place` block without a `decreases` line)."""
    if not info:
        return False
    places = info.get("places") or {}
    for txt in places.values():
        if not isinstance(txt, str):
            continue
        for blk in re.findall(r"(?m)^place\b[^{]*\{([^}]*)\}", txt):
            if not re.search(r"(?m)^\s*decreases\b", blk):
                return True
    return False


def _find_shift_xor_rotate_line(info, row):
    """Detect `(expr << K) ^ (expr >> M)` with `K + M == 32` in source (a common vector rotate mistake)."""
    pat = re.compile(
        r"\(([^()]+?)\s*(<<|>>)\s*(\d+)\)\s*\^\s*\(([^()]+?)\s*(<<|>>)\s*(\d+)\)"
    )
    candidates = []
    if row and row.get("file") and os.path.exists(row["file"]):
        try:
            with open(row["file"], encoding="utf-8") as fh:
                for lno, ln in enumerate(fh, 1):
                    candidates.append((lno, ln.split("//")[0]))
        except OSError:
            pass
    if not candidates and info and info.get("line_map"):
        for r in info["line_map"]:
            if r.get("hl_src"):
                candidates.append((r["line"], r["hl_src"]))
    for lno, txt in candidates:
        for m in pat.finditer(txt):
            e1, op1, k1, e2, op2, k2 = m.groups()
            if op1 != op2 and e1.strip() == e2.strip() and int(k1) + int(k2) == 32:
                return lno, m.group(0).strip()
    return None


def _called(asm_s, tail=False):
    """The function the instruction of a row calls (`call f`, `bl f`; with `tail`, `jmp f` and `b f` as well),
    or None. A row for x86-64 writes the name as `CALL(f)`: the name a linker knows the function by."""
    m = re.match(r"^(?:call|bl|jmp|b)\s+(?:CALL\()?([A-Za-z_]\w*)\)?$" if tail else r"^(?:call|bl)\s+(?:CALL\()?([A-Za-z_]\w*)\)?$",
                 (asm_s or "").strip())
    return m.group(1) if m else None


def _below_int(rb):
    if isinstance(rb, int):
        return rb
    if isinstance(rb, tuple) and len(rb) == 2 and rb[0] == "num" and isinstance(rb[1], int):
        return rb[1]
    return None


def _returns_below_mismatch_hint(row, contract, arith, contracts, info=None):
    """If `need entail` fails at `ret` or a tail-call against this function's own `returns ... below K`."""
    if not row or not isinstance(contract, dict) or not arith or arith.get("kind") != "entail":
        return None
    asm_s = (row.get("asm") or "").strip()
    tail_fn = _called(asm_s, tail=True) if not _called(asm_s, tail=False) else None
    if asm_s != "ret" and not tail_fn:
        return None
    my_below = _below_int(contract.get("ret_below"))
    if my_below is None or my_below <= 0:
        return None
    want = f"<= {my_below - 1}"
    if not any(g.rstrip().endswith(want) for g in (arith.get("goals") or ())):
        return None
    hm = info.get("hl_meta") if isinstance(info, dict) else None
    inferred = isinstance(hm, dict) and hm.get("inferred_ret_below") == my_below
    src_tag = f"from inferred `returns ... below {my_below}`" if inferred else f"from `returns ... below {my_below}`"
    cal_below = None
    if tail_fn and contracts and isinstance(contracts.get(tail_fn), dict):
        cal_below = _below_int(contracts[tail_fn].get("ret_below"))
    if cal_below is not None and cal_below > my_below:
        return (
            f"hint: required here: result <= {my_below - 1} ({src_tag}), "
            f"while `{tail_fn}` only guarantees `below {cal_below}`; tighten the bound established on "
            f"this return path or in `{tail_fn}` (only widen `below` if this is an editable helper contract)"
        )
    return (
        f"hint: required here: result <= {my_below - 1} ({src_tag}); "
        f"tighten the bound established on this return path or loop/callee "
        f"(only widen `below` if this is an editable helper contract, never a fixed entry contract)"
    )


def _trace_hint(reason, info, contract, row, contracts):
    """Explain the permission at a call, or the promise within a helper.

    The failing register can hold a pointer or length. Name a `trace`
    parameter only when the calling convention puts that number there."""
    if not isinstance(contract, dict):
        return None
    match = re.search(r"the callee's contract lets its trace depend on (\w+),", reason)
    if match:
        reg = match.group(1)
        name = _called((row or {}).get("asm"), tail=True)
        callee = (contracts or {}).get(name)
        inputs = (_cget(callee, "calling") or {}).get("in") or {}
        trace = _cget(callee, "trace") or ()
        param = next((p for p, kind in _cget(callee, "args") or ()
                      if kind == "number" and p in trace and inputs.get(p) == reg), None)
        action = "Pass only a value the caller allows to affect the trace."
        if param is None:
            return f"hint: check the value in `{reg}`. {action}"
        return (f"hint: `{name}` marks `{param}` as `trace`. {action} "
                f"If you control `{name}`, you can instead remove `trace` from `{param}` "
                "and prove the stronger contract.")
    listed = [str(x) for x in contract.get("trace") or ()]
    if contract.get("calling") is None or not ("a jump on a flag" in reason or "an address may depend" in reason):
        return None
    # Inside a function that another one calls: a parameter not marked `trace`.
    params = [(str(nm), str(ty).strip()) for nm, ty in contract.get("args") or ()]
    missing = [nm for nm, ty in params if nm not in listed and ty in ("number", "u64", "u32", "u8", "byte", "any")]
    if not missing:
        missing = [nm for nm, _ in params if nm not in listed]
    if not missing:
        return None
    quoted = ", ".join(f"`{x}`" for x in missing)
    name = (info or {}).get("name") or "this function"
    head = (f"hint: `fn {name}` keeps {quoted} out of the trace; "
            f"if what its callers pass for {quoted} may show, mark {quoted} with `trace` in its parameter type")
    return (head + " (every caller is then held to pass only what may show), else keep "
            + ("it" if len(missing) == 1 else "them") + " out of jumps and indexes (`select` chooses without a jump)")


_RECIPE_LINE = re.compile(r"(?m)^    line (\d+): `(stack\(\w+\)) (?:let|var) (\w+)`$")
_RECIPE_PARAM_LINE = re.compile(r"(?m)^    line (\d+): `(stack\(\w+\)) (\w+): [^`]+`$")
_ALSO = re.compile(r"\n\nalso, in fn `\w+`:\n")


def _union_stack_qualifier(existing: str, added: str) -> str | None:
    """Union two `stack` / `stack(arch)` qualifiers; return None if `added` adds nothing new."""
    def _arches(q: str) -> set[str]:
        m = re.fullmatch(r"stack\s*\(\s*([^)]+)\s*\)", q.strip())
        if m:
            return {a.strip() for a in m.group(1).split(",") if a.strip()}
        return {"x86_64", "arm64"}
    old_a, add_a = _arches(existing), _arches(added)
    if add_a <= old_a:
        return None
    both = old_a | add_a
    if both >= {"x86_64", "arm64"}:
        return "stack"
    return f"stack({next(iter(both))})"


def _find_fn_param_span(text: str, start_line_idx: int, fn_name: str | None = None) -> tuple[int, int] | None:
    """Return `(open_paren_pos, close_paren_pos)` for the `fn <name>(...)` header starting on
    0-based `start_line_idx`, skipping `//` comments inside `(...)` so edits never escape that
    function's signature. Refuses comment-only lines or mismatched function names."""
    pos = 0
    for _ in range(start_line_idx):
        nl = text.find("\n", pos)
        if nl < 0:
            return None
        pos = nl + 1
    nl_end = text.find("\n", pos)
    first_line = text[pos:] if nl_end < 0 else text[pos:nl_end]
    first_code = first_line.partition("//")[0]
    m_fn = re.match(r"^\s*(?:inline\s+|export\s+|pub\s+)*fn\s+(\w+)\s*\(", first_code)
    if not m_fn:
        return None
    if fn_name is not None and m_fn.group(1) != fn_name:
        return None
    n = len(text)
    open_p = pos + m_fn.end() - 1
    i = open_p + 1
    depth = 1
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i + 2)
            i = n if nl < 0 else nl + 1
            continue
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return (open_p, i)
        i += 1
    return None


def _param_hits_with_fn(report: str) -> list[tuple[str | None, str, str, str]]:
    """Extract `(fn_name_or_None, line_str, how, param_name)` for each checked param recipe line."""
    cur_fn: str | None = None
    out = []
    for ln in report.splitlines():
        m_fn = re.search(r"\bin fn `(\w+)`:", ln)
        if m_fn:
            cur_fn = m_fn.group(1)
        m_p = _RECIPE_PARAM_LINE.match(ln)
        if m_p:
            out.append((cur_fn, m_p.group(1), m_p.group(2), m_p.group(3)))
    return out


def with_declarations_on_the_stack(text, report):
    """Apply the declarations that a checked register report names: each local `let` / `var` line gets
    the reported `stack` / `stack(arch)` prefix, and each signature parameter within that function's
    `(...)` header gets `how` (unioning with any existing other-arch `stack(...)` qualifier).
    Returns None where the report names no checked plan, a declaration is not in that header, or
    a target already covers that arch."""
    if "(checked by lowering it so):" not in report:
        return None
    local_hits = _RECIPE_LINE.findall(report)
    param_hits = _param_hits_with_fn(report)
    if not local_hits and not param_hits:
        return None
    lines = text.split("\n")
    for num, how, name in local_hits:
        k = int(num) - 1
        if not 0 <= k < len(lines):
            return None
        code_part, sep, comment_part = lines[k].partition("//")
        m_ex = re.search(rf"\b(stack(?:\s*\([^)]*\))?)\s+(?=(?:let|var)\s+{re.escape(name)}\b)", code_part)
        if m_ex:
            merged = _union_stack_qualifier(m_ex.group(1), how)
            if merged is None:
                return None
            code_part = code_part[:m_ex.start(1)] + merged + code_part[m_ex.end(1):]
        else:
            code_part, n = re.subn(rf"\b(?=(?:let|var)\s+{re.escape(name)}\b)", how + " ", code_part, count=1)
            if n != 1:
                return None
        lines[k] = code_part + sep + comment_part
    cur_text = "\n".join(lines)
    for fn_nm, num, how, name in param_hits:
        k = int(num) - 1
        span = _find_fn_param_span(cur_text, k, fn_name=fn_nm)
        if span is None:
            return None
        open_p, close_p = span
        inner = cur_text[open_p + 1:close_p]
        masked = re.sub(r"//[^\n]*", lambda m: " " * len(m.group(0)), inner)
        m_ex = re.search(rf"(?<![\w.])(stack(?:\s*\([^)]*\))?)\s+{re.escape(name)}\s*:", masked)
        if m_ex:
            merged = _union_stack_qualifier(m_ex.group(1), how)
            if merged is None:
                return None
            new_inner = inner[:m_ex.start(1)] + merged + inner[m_ex.end(1):]
        else:
            m_p = re.search(rf"(?<![\w.])({re.escape(name)})\s*:", masked)
            if not m_p:
                return None
            new_inner = inner[:m_p.start(1)] + how + " " + inner[m_p.start(1):]
        cur_text = cur_text[:open_p + 1] + new_inner + cur_text[close_p:]
    return cur_text


def after_the_declarations(args, report):
    """What comes after the declarations of a register report are written: the source with them in place is
    packed in a directory of its own under a small deterministic prover query cap, and what that gives is
    said with the report, so that the coder does not spend one turn on writing them and the next on what was
    behind them. Nothing is written where `ode pack` was told to write, and the source stays refused: the
    compiler puts no variable on the stack by itself. None where there is nothing to add: the report gives
    no checked declarations, or what the compiler stops at with them written is in the report already (the
    refusal of another function). A fault of the tool in this second packing is said in one line and does
    not take the report away."""
    import ode_audit
    if not args.source:
        return None
    try:
        with open(args.source, encoding="utf-8") as f:
            src_text = f.read()
    except OSError:
        return None
    moved = with_declarations_on_the_stack(src_text, report)
    if moved is None:
        return None
    here = os.path.dirname(os.path.abspath(args.source))
    td = tempfile.mkdtemp(prefix="ode_ahead_")
    lookahead_caps = {
        "ODE_PROVE_MAX_ASKS": "80",
        "ODE_PROVE_MAX_LIVES": "32",
        "ODE_PROVE_MAX_CHURN": "40",
        "ODE_PROVE_MAX_WORK": "100000",
    }
    saved_env = {k: os.environ.get(k) for k in lookahead_caps}
    try:
        for k, v in lookahead_caps.items():
            os.environ[k] = v
        src = os.path.join(td, os.path.basename(args.source))
        with open(src, "w", encoding="utf-8") as f:
            f.write(moved)
        head = "  with these declarations written, and nothing else changed, "
        try:
            res = ode_audit.pack_verified(
                src, os.path.join(td, "ahead.o"),
                fn_name=args.fn, target=args.target,
                c_abi=args.c_abi, stores=list(args.store or []) + [here], verifier=args.verifier,
            )
        except ode_audit.PackProofError as exc:
            raw_msg = str(exc) or ""
            if ("search budget exceeded" in raw_msg
                    or "stopped early" in raw_msg
                    or "the quick search stopped early" in raw_msg):
                return head + "the source compiles cleanly (apply the stack declarations above to run the full proof)"
            by_sym = {exc.fn_sym: exc.info} if (exc.fn_sym and exc.info) else {}
            diag, _ = format_source_diagnostic(
                by_sym, exc.pc, exc.fn_sym, exc.reason,
                target=exc.target, contract=exc.contract, spec_text=exc.spec_text,
            )
            note = getattr(exc, "extra_note", "") or ""
            said = (diag + ("\n" + note if note else "")).replace(src, args.source)
            return head + "the source compiles, and the proof then stops here:\n" + said
        except (Exception, SystemExit) as exc:
            said = str(exc).replace(src, args.source)
            if not isinstance(exc, ValueError) and type(exc).__name__ not in ("UnifiedErr", "Err"):
                return f"  (what comes after these declarations was not worked out: {type(exc).__name__}: {said.split(chr(10))[0]})"
            # what the compiler stops at now: said where the report does not have it
            new = [one for one in _ALSO.split(said) if one not in report]
            if not new:
                return None
            return head + "the compiler stops next at:\n" + "\n\n".join(new)
        return head + f"the source is {res['verdict']} (" + ", ".join(sorted(res["verifiers"])) + ")"
    finally:
        for k, v in saved_env.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        shutil.rmtree(td, ignore_errors=True)


def _fixed_count_args(contract, name=None):
    """The arguments of the contract that are fixed 32-bit word runs (`step: 4 u32`, `cv`, `block`), as (name, kind);
    only the one called `name`, where a name is given."""
    args = _cget(contract, "args") or []
    args = [arg for arg in args if isinstance(arg, (tuple, list)) and len(arg) == 2]
    # (in the statement of an exported function the arguments are `a0`, `a1`, ... in their order)
    m_nth = re.fullmatch(r"a(\d+)", name or "")
    if m_nth and name not in [arg[0] for arg in args] and int(m_nth.group(1)) < len(args):
        name = args[int(m_nth.group(1))][0]
    found = []
    for arg in args:
        k = str(arg[1]).strip()
        if (re.fullmatch(r"\d+ u32", k) or k in ("cv", "block")) and (name is None or arg[0] == name):
            found.append((arg[0], k))
    return found


def _fixed_count_hint(contract, name):
    """A fixed word run is read as aligned 32-bit words."""
    found = _fixed_count_args(contract, name)
    nm = found[0][0] if len(found) == 1 else "buf"
    return (
        f"hint: read the words of `{nm}` at constant byte offsets divisible by four. "
        f"For individual bytes or offsets not divisible by four, use `{nm}: &[u8; N]` or `{nm}: &[u8]`."
    )


def _unwritten_list_hint(info, contract, row):
    """A byte-list postcondition needs evidence for all output bytes."""
    leaves = _cget(contract, "leaves") or []
    runs = [lv.get("name") for lv in leaves if isinstance(lv, dict) and lv.get("name")]
    run = runs[0] if len(runs) == 1 else "out"
    loops = ((info or {}).get("hl_meta") or {}).get("loops") or []
    line = row.get("line") if row else None
    sites = [str(lp["line"]) for lp in loops if line is None or lp.get("end_line", lp["line"]) < line]
    where = f" (preceding loop lines: {', '.join(sites)})" if sites else ""
    return (
        f"hint: `ensures {run} == f(args)` needs a proof for every output byte. "
        f"For a loop that writes a prefix, state `invariant {run}[0..i] == f(args)[0..i]`{where}. "
        "Check that the final prefix and any later stores cover the whole output."
    )


def _local_buf_names(info):
    """Return names of local stack `buf` arrays recorded in `hl_meta.var_map`."""
    hm = info.get("hl_meta") if isinstance(info, dict) else None
    if not isinstance(hm, dict):
        return []
    return [
        vnm for vnm, role, _loc, _note in (hm.get("var_map") or ())
        if isinstance(role, str) and role.startswith("buf[")
    ]


def _local_buf_unroll_hint(info, row, *, is_vec=False):
    """Return an `unroll` hint when a non-unrolled loop accesses a local stack `buf` dynamically."""
    bufs = _local_buf_names(info)
    if not bufs:
        return None
    hm = info.get("hl_meta") or {}
    loops = hm.get("loops") or []
    src_line = (row.get("src") or "") if isinstance(row, dict) else ""
    row_line = row.get("line") if isinstance(row, dict) else None
    used = [b for b in bufs if re.search(rf"\b{re.escape(b)}\b", src_line)]
    if not used and not loops:
        return None
    shown = ", ".join(f"`{b}`" for b in (used or bufs))
    lp_note = ""
    if loops:
        encl = [
            lp for lp in loops
            if row_line is not None and lp["line"] <= row_line <= lp.get("end_line", lp["line"])
        ]
        if encl:
            lp_lns = ", ".join(str(ln) for ln in sorted({lp["line"] for lp in encl}))
            lp_note = f" (enclosing loop line {lp_lns})"
        elif row_line is None:
            lp_lns = ", ".join(str(ln) for ln in sorted({lp["line"] for lp in loops}))
            lp_note = f" (loop line {lp_lns})"
    if not is_vec and any(re.search(rf"\b{re.escape(b)}\.u(?:16|32|64)\s*\(", src_line) for b in (used or bufs)):
        b0 = (used or bufs)[0]
        return (
            f"hint: dynamic multi-byte loads (`.u32`/`.u64`) on local stack `buf` {shown} require {shown} to carry a retained byte-ensuring call on every path reaching this load{lp_note} — "
            f"across a `join`, each arriving branch must retain the same byte-ensuring call descriptor with arguments already in scope before the branch; "
            f"otherwise use `unroll` for constant offsets or pass a caller-supplied buffer parameter"
        )
    kind = "vector load/store on local stack `buf`" if is_vec else "local stack `buf`"
    join_note = (
        " (callee-filled `buf` reads work dynamically, including across `join` when every arriving branch retains the same scope-bounded call; manually filled `buf`s require constant offsets)"
        if not is_vec else ""
    )
    return (
        f"hint: {kind} {shown} requires a constant byte offset at verification time{lp_note} — "
        f"use `unroll` on fixed-count loops indexing it (e.g. `unroll i in 0..N`), "
        f"or pass a caller-supplied buffer parameter{join_note}"
    )


def _diagnostic_hint(reason, target, info=None, contract=None, row=None, arith=None, contracts=None, obligation=None):
    """Produce one concrete, actionable hint tailored to the refusal reason."""
    is_hl = bool(info and info.get("hl_meta"))
    m_need = re.search(r"instruction needs `([^`]+)` of the processor", reason)
    if m_need:
        need_w = m_need.group(1)
        c_needs = _cget(contract, "needs") or []
        if c_needs:
            cur = "`" + ", ".join(f"needs({w})" if cond is None else f"needs({w} if {cond[0]} == {cond[1]})" for w, cond in c_needs) + "`"
        else:
            cur = "nothing"
        if row is not None:
            insn = (row.get("hl_src") or row.get("typed") or row.get("asm") or "").strip()
            return f"line {row['line']}: `{insn}` needs `{need_w}` of the processor, and the contract says {cur}: write `needs({need_w})`"
        return f"instruction needs `{need_w}` of the processor, and the contract says {cur}: write `needs({need_w})`"
    m_unk = re.search(r"unknown processor feature `([^`]+)`", reason)
    if m_unk:
        import table as _isa_table
        tab_p = os.path.join(ROOT, "arm64", "arm64.tab") if target == "arm64" else os.path.join(ROOT, "core", "x86.tab")
        known = ", ".join(sorted(_isa_table.features(tab_p).keys()))
        return f"hint: `{m_unk.group(1)}` is not a processor feature of {target} (known: {known})"
    if "with no place" in reason:
        line_note = f" (right above line {row['line']})" if row else ""
        if is_hl:
            return f"hint: add a `while`/`for` `invariant ...` and `decreases ...` clause{line_note} stating loop bounds"
        return f"hint: add a loop `invariant` at the loop head{line_note} stating bounds on loop counters and pointers"
    if "values kept out of the trace" in reason:
        with_helper = _trace_hint(reason, info, contract, row, contracts)
        if with_helper is not None:
            return with_helper
        td = _cget(contract, "trace") or []
        listed = ", ".join(str(x) for x in td) if td else "(none)"
        return (f"hint: `trace` parameters are {listed}; avoid branching/indexing on non-`trace` inputs, "
                f"use `select`/branchless instructions, or check whether a called helper omits `trace` on an argument it branches on")
    if "register a callee keeps" in reason:
        m_reg = re.search(r"register a callee keeps \(([^)]+)\)", reason)
        if m_reg:
            reg = m_reg.group(1)
            return (
                f"hint: `{reg}` is in this function's effective `preserves` set but did not hold its entry value at `ret`; "
                f"check prologue/epilogue save-restore and loop `keep` preservation for `{reg}`"
            )
        saved = CALLEE_SAVED_ARM if target == "arm64" else CALLEE_SAVED_X86
        touched = []
        if info and info.get("line_map"):
            asm_all = "\n".join(r["asm"] for r in info["line_map"])
            touched = sorted(r for r in saved if re.search(rf"\b{r}\b", asm_all))
        if touched:
            return f"hint: check save/restore symmetry for callee-saved register(s) referenced in function: {', '.join(touched)}"
        return "hint: save every modified callee-saved register on entry and restore it before `ret`"
    if "more stack than this function's contract allows" in reason:
        fsz = _local_frame_bytes(info)
        slot_note = "8 B return address + " if target != "arm64" else ""
        if is_hl:
            hm = info.get("hl_meta") if isinstance(info, dict) else None
            if isinstance(hm, dict) and hm.get("self_call_line") is not None and hm.get("dec_var"):
                loc_s = int(hm.get("local_stack", fsz))
                eff_s = int(hm.get("eff_stack", loc_s))
                cal_s = int(hm.get("max_call_callee_stk", 0))
                dvar = hm["dec_var"]
                cal_note = f" + callees {cal_s} B = {eff_s} B base" if cal_s else f" ({eff_s} B base)"
                omit_note = " (or omit `stack` on this private helper to auto-compute)" if hm.get("is_priv") else ""
                return (
                    f"hint: local frame is {loc_s} B{cal_note}, plus {loc_s} B per recursive call "
                    f"(direct self-recursion uses `call`/`bl`, not a tail jump) — "
                    f"use at least `stack {eff_s} + {loc_s} * {dvar}`{omit_note}; "
                    f"if total depth exceeds the caller's fixed `stack`, rewrite as a `for`/`while` loop"
                )
            return (
                f"hint: local frame is {fsz} B; a `call`/`bl` also needs the call slot ({slot_note}callee stack) — "
                f"for recursive helpers, `stack` must cover full recursion depth (e.g. `stack(64 + 64 * depth)`), "
                f"or omit `stack` on private helpers to auto-compute"
            )
        return (
            f"hint: local frame is {fsz} B; a `call`/`bl` also needs the call slot ({slot_note}callee stack) — "
            f"raise the caller’s `stack(N)` or reduce the size of its frame"
        )
    if "no rule for &" in reason or "no rule for |" in reason or "no rule for ^" in reason:
        return (
            "hint: scalar bitwise `&`/`|`/`^` in specifications require non-negative operands below 2**64; "
            "for bit-extraction masks in specs, `% 256` / `/ 256` (powers of two) are also available"
        )
    if "need branch" in reason:
        if is_hl:
            return (
                "hint: prover hit branch-path explosion; merge paths with `join invariant ...` "
                "(placed before decrementing a `while` `decreases` variable) or split dispatch cases into helper `fn`s"
            )
        return "hint: prover hit branch-path explosion; insert a `join invariant` or split into helper functions"
    if "need entail" in reason:
        asm_s = (row.get("asm", "") if row else "").strip()
        bh = _returns_below_mismatch_hint(row, contract, arith, contracts, info=info)
        if bh:
            return bh
        if re.match(r"^sub\s+(?:sp|rsp)\b", asm_s):
            return (
                f"hint: function prologue `{asm_s}` exceeds the contract's `stack` budget; "
                f"raise `stack(N)` (including base constant of symbolic `stack(A + B * depth)`) or reduce live registers/`frame var`s"
            )
        if re.match(r"^(?:call|bl)\s+", asm_s):
            fsz = _local_frame_bytes(info)
            # High-Level `hl_meta["local_stack"]` (`hl_alloc.total_stack`) already includes the
            # x86-64 8-byte `call` return-address slot; only raw assembly frames omit it.
            hl_has_slot = isinstance((info or {}).get("hl_meta"), dict) and bool(info["hl_meta"].get("local_stack"))
            slot_b = 8 if (target != "arm64" and not hl_has_slot) else 0
            slot_note = "8 B return address + " if slot_b else ""
            raw_g = (arith or {}).get("raw_goals") or []
            neg_const = any(g and len(g) >= 1 and g[0] < 0 and all(a == 0 for a in g[1:]) for g in raw_g)
            called = _called(asm_s)
            my_stk = contract.get("stack") if isinstance(contract, dict) else None
            cal_stk = contracts[called].get("stack") if (called and contracts and isinstance(contracts.get(called), dict)) else None
            if isinstance(my_stk, int) and isinstance(cal_stk, int) and fsz + slot_b + cal_stk > my_stk:
                return (
                    f"hint: call/bl stack budget exhausted (local frame {fsz} B + {slot_note}callee `{called}` stack {cal_stk} B "
                    f"= {fsz + slot_b + cal_stk} B > caller contract `stack {my_stk}`)"
                )
            if neg_const:
                return (
                    f"hint: call/bl precondition (or symbolic stack budget) failed at `{asm_s}` — goal reduced to a negative constant "
                    f"(check argument values/order against callee `requires`, and verify caller `stack` covers local frame {fsz} B + {slot_note}callee stack)"
                )
            return (
                f"hint: call/bl precondition or stack budget failed at `{asm_s}` (local frame is {fsz} B + {slot_note}callee stack); "
                f"check callee `requires` bounds and whether caller `stack` covers frame + callee stack"
            )
        if row and re.match(r"^\s*sub\b", asm_s):
            if is_hl:
                return (
                    "hint: exact `-` requires operand >= subtrahend (no underflow); guard before subtracting, "
                    "add the lower bound to `invariant`, or use wrapping `-%` if mod-2^64 wraparound was intended"
                )
            return (
                "hint: unsigned `sub` requires operand >= subtrahend (no underflow); guard before subtracting or, "
                "in branchless `cmov*`/`csel` code, shift intermediate values up by a positive constant +K and subtract K at the end"
            )
        if is_hl and re.match(r"^add\b", asm_s):
            hl_line = str((row or {}).get("hl_src") or "")
            if re.search(r"\[\s*[^\]]+\s*\]|\.u(?:16|32|64)\s*\(", hl_line) and any(
                re.search(r"2\^64 - \d+", str(g)) for g in ((arith or {}).get("goals") or ())
            ):
                return (
                    "hint: buffer address `base + index` must stay strictly below `base + len` (<= 2^64 - 1); "
                    "guard `index < buf.len` (strict `<`, not `<=`) or `index + W <= buf.len` for W-byte loads/stores, "
                    "and carry that bound in `invariant`"
                )
            return (
                "hint: exact `+` requires sum <= 2^64 - 1; for modular/masked arithmetic (e.g. `(a + b) & 4294967295`) "
                "use wrapping `+%`, annotate helper `fn`s with a bounded return (`-> u32`, `-> u8`, or `-> u64<0..N>`) "
                "so callers know their return range, or guard/bound operands explicitly"
            )
        if is_hl and re.match(r"^lea\b", asm_s):
            return (
                "hint: pointer address could pass buffer end or 2^64 - 1; for a W-byte load (`.u32` = 4 B, `.u64` = 8 B) "
                "at `off + stride * k`, keep `invariant off + max_idx + W <= len` (e.g. `ab + 64 <= rn` for 16 `u32` lanes)"
            )
        if is_hl:
            return (
                "hint: how do I know this bound holds here? Check off-by-one guards, add the bound to the loop's `invariant` clause, "
                "or inline a small helper (`inline fn`) if callers need its internal bounds"
            )
        return "hint: check off-by-one bounds, guard before memory access/shift, or strengthen the loop `invariant`"
    if "need below" in reason:
        fact_blob = "\n".join(arith.get("facts") or ()) if isinstance(arith, dict) else ""
        if is_hl and ("18446744073709551616*" in fact_blob or "18446744073709551616*" in reason):
            return (
                "hint: wrapping subtraction/addition (`-%`/`+%`) inside an inlined helper or repeated `select(...)` "
                "left mod-2^64 wrap quotients that hide range bounds across a `join` — move the single-element decode/check "
                "into a plain helper `fn` (with `ensures result == <spec_expr>`), "
                "or test ranges directly (`c >= lo && c <= hi`) instead of `(c -% lo) <= (hi - lo)`"
            )
        if is_hl:
            return (
                "hint: this specification condition or bound was not decided from the facts here "
                "(it need not hold on every input — do not add a blanket guard if the spec allows both cases); "
                "mirror the spec's branch condition, carry the missing relation in `invariant` / `join invariant ...`, "
                "or factor an inner scan into a small contracted helper `fn`"
            )
        return (
            "hint: if a specification `if` condition tests this inequality, test it with a branch or conditional select "
            "(`cmov*`/`csel`). Use `join invariant ...` at a merge or strengthen the loop invariant."
        )
    if "need know" in reason:
        return "hint: split on the missing comparison or add an explicit branch/invariant establishing the condition"
    if "need compare" in reason:
        if is_hl:
            td = {str(x) for x in (_cget(contract, "trace") or ())} if isinstance(contract, dict) else set()
            cmp_text = (arith.get("goal") or "") if isinstance(arith, dict) else ""
            # Only advise a machine `if` branch when the compared goal is non-empty, contains zero
            # unnamed symbolic variables (`v\d+`), and every parenthesized source variable `(name)`
            # in the goal is a `trace`-authorized parameter. Otherwise keep advice branch-safe.
            named_vars = re.findall(r"\(([A-Za-z_]\w*)\)", cmp_text)
            has_unnamed = bool(re.search(r"\bv\d+\b", cmp_text))
            all_trace = bool(td and named_vars and not has_unnamed and all(v in td for v in named_vars))
            if not all_trace:
                return (
                    "hint: specification condition not decided here — should the comparison have the same answer on every input? "
                    "If so, add the missing bound or equality to `invariant`/`join invariant`. "
                    "If both cases are reachable, factor the step into a helper with an exact `ensures` contract "
                    "(never add a machine branch on data kept out of the trace)."
                )
            return (
                "hint: specification condition not decided (`==`/`!=`) here; "
                "follow the specification's `if` branch order (branch explicitly on each `trace`-authorized case guard before combined error paths), "
                "use `if ... { ... } else { ... }` when `trace`-authorized, "
                "merge paths with `join invariant ...`, or add the relation to `invariant`"
            )
        return "hint: the specification tests these two for equality (`==`/`!=`) at this point; make the code compare them and branch first (so each path knows the answer), merge branches with a `join invariant`, or state the relation in the loop invariant"
    if "reached 14 specification definition opens" in reason or (
        "need spec" in reason and re.search(r"(?m)^o\s+(1[2-9]|[2-9]\d)\b", reason)
    ):
        if is_hl:
            # Only advise `join invariant` for replicated/unrolled code, NOT ordinary runtime `for`/`while` loops!
            in_runtime_loop = False
            if isinstance(info, dict) and isinstance(row, dict) and row.get("line") is not None:
                hm = info.get("hl_meta") or {}
                rl = row["line"]
                for lp in (hm.get("loops") or ()):
                    if lp.get("line") is not None and lp["line"] <= rl <= lp.get("end_line", lp["line"]):
                        in_runtime_loop = True
                        break
            if in_runtime_loop:
                return (
                    "hint: reached the specification unfolding depth limit inside this loop — "
                    "factor the inner `spec fn` into a checked helper `fn` whose `ensures result == ...` names it, "
                    "or state `invariant v == inner_spec(...)` on the loop so the outer `spec fn` need not unfold here"
                )
            is_ret_site = bool(
                (isinstance(row, dict) and str(row.get("asm") or "").strip() == "ret")
                or (isinstance(obligation, dict) and "return" in str(obligation.get("site") or "").lower())
            )
            if is_ret_site:
                return (
                    "hint: reached the specification unfolding depth limit at function return — "
                    "factor intermediate specification stages into small contracted helper `fn`s whose `ensures` match the named `spec fn` boundaries"
                )
            return (
                "hint: reached the unfolding depth limit for a single step — "
                "for long replicated (`unroll`) loops, insert `join invariant ...` every 8 steps to split the unfolding"
            )
        return (
            "hint: reached the verifier's unfolding depth limit for a single step — "
            "for >12x replicated loops, insert a zero-instruction mid-loop `join invariant` "
            "(without `decreases`) every 8 steps to split the unfolding into 8 + 8"
        )
    if "need spec" in reason:
        if is_hl:
            return (
                "hint: how does this expression connect to the specification? Check that loop `invariant` links your accumulator "
                "to the `spec fn`, that helper `fn` `ensures result == ...` matches the exact spec call, or insert `join invariant ...`"
            )
        return "hint: the prover could not match symbolic register/memory values to the specification formula here; check the loop `invariant`, guard bounds, or split multi-way dispatch into small `calling` helper functions"
    if "where the written places begin is not known by a number from where they began before" in reason:
        m_pn = re.search(r"prev=([^,)]+),\s*now=([^)]+)", reason)
        span_note = f" (previous cursor `{m_pn.group(1).strip()}` vs current `{m_pn.group(2).strip()}`)" if m_pn else ""
        return (
            f"hint: could not relate the new output-range start cursor to the previous one by a constant integer{span_note} — "
            "either (a) the start cursor lost its equality across an inner loop or branch/join (keep the cursor variable "
            "invariant in the inner loop or chain a second sequential loop from the exact prior end variable `end` / state "
            "`invariant start == prev_end`), or (b) the loop body advances `pos` by a non-constant stride or skips bytes "
            "between the previous `pos` and the next `pos`"
        )
    if "is not one expression" in reason and "wrote" in reason:
        return "hint: state the output prefix with `invariant out[0..i] == f(args)[0..i]`"
    if "a read of a run given only to write" in reason or "bytes of a run given only to write" in reason:
        return (
            "hint: a pure write-only output buffer (`out`) cannot be read (preserving exclusive streaming / no-RFO safety); "
            "keep intermediate values in registers or stack `buf`s, or mark the buffer in-out if the contract specifies reading it"
        )
    if "-byte call output must cover whole 4-byte words" in reason:
        return ("hint: for a partial frame cell, return the scalar and store it in the caller, "
                "or pass storage for whole 8-byte cells; writable runs use whole 4-byte words")
    if "a called function is given to write what is not whole words of a run" in reason:
        return "hint: the callee needs whole 4-byte words of a writable run or whole 8-byte cells in the caller’s frame"
    if "a read of a run of a fixed count" in reason:
        return _fixed_count_hint(contract, None)
    m_name = re.search(r"the name (\w+) stands for nothing here", reason)
    if m_name and _fixed_count_args(contract, m_name.group(1)):
        return _fixed_count_hint(contract, m_name.group(1))
    if m_name and m_name.group(1) in _local_buf_names(info):
        bname = m_name.group(1)
        return (
            f"hint: `{bname}` is a local stack buffer/struct, not a contract buffer parameter, so specification clauses "
            f"(`invariant`/`ensures`) cannot name it; if `{bname}` is written once before the loop by a contracted helper "
            f"and only read inside the loop, its proven value survives the loop automatically — omit `{bname}` from "
            f"`invariant` (or copy its scalar fields into local `let`s before the loop; for tiny fixed loops, use `unroll`)"
        )
    if m_name:
        nm = m_name.group(1)
        return (
            f"hint: `{nm}` is not in scope in this specification expression — check spelling, "
            f"qualify imported `use` definitions as `alias.{nm}`, and note that local `fn` variables or "
            f"stack arrays cannot be named in contracts unless passed as contract parameters"
        )
    if ("neither of the frame nor of a run given" in reason
            or "a write to a run given only to read, or to no run given" in reason):
        bh = _local_buf_unroll_hint(info, row, is_vec=False)
        if bh:
            return bh
        return (
            "hint: this memory address did not match a contract buffer parameter (`base + offset`) or a constant stack-frame offset; "
            "index buffer parameters directly (`buf[i]` / `buf.u32(off)`) rather than walking a mutated pointer without "
            "`invariant p == buf + ...`, and add `unroll` to fixed-count `for` loops indexing a local stack array"
        )
    if ("bytes that are of no run of words given to read" in reason
            or "bytes written to what is no run given to write" in reason):
        bh = _local_buf_unroll_hint(info, row, is_vec=True)
        if bh:
            return bh
        return (
            "hint: vector loads/stores (`.u32x4`, `.u32x16`) require a constant byte offset into a local stack array "
            "or a fixed-count contract buffer parameter (add `unroll` to fixed-count `for` loops so `i * 16` folds to a constant)"
        )
    if "a product of two unknowns: not here yet" in reason:
        return (
            "hint: this refusal came from evaluating a specification expression (`ensures` / `spec fn`) where neither factor of `*` resolved to a constant "
            "(not from runtime code) — write a piecewise `spec fn` with a literal factor in each case (e.g. `if k == 0 { x } else if k == 1 { x * 2 } ...`)"
        )
    if ("a use of a definition can only be said to be equal to a number" in reason
            or "two uses of definitions can only be said to be equal" in reason):
        bad_cl = None
        _def_call_re = re.compile(r"\b[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)?\s*\(")
        if isinstance(info, dict) and isinstance(row, dict):
            rl = row.get("line")
            hm = info.get("hl_meta") or {}
            ob_idx = obligation.get("idx") if isinstance(obligation, dict) else None
            if ob_idx is not None and rl is not None:
                for rec in list(hm.get("loops") or ()) + list(hm.get("joins") or ()):
                    if rec.get("line") == rl or rec.get("inst_line") == rl:
                        pfs = rec.get("place_facts") or ()
                        if 0 <= ob_idx < len(pfs):
                            bad_cl = str(pfs[ob_idx][1]).strip()
                            break
            if not bad_cl:
                for lp in (hm.get("loops") or ()):
                    if rl is None or lp.get("line") == rl:
                        for mc in (lp.get("maintains") or ()):
                            if re.search(r"(?:<=|>=|<|>)", mc) and _def_call_re.search(mc):
                                bad_cl = mc.strip()
                                break
                    if bad_cl:
                        break
            if not bad_cl:
                hl_src = str(row.get("hl_src") or "").strip()
                m_jm = re.match(r"^join\s+invariant\s+(.+)$", hl_src)
                if m_jm:
                    parts, cur_p, dep = [], [], 0
                    for ch in m_jm.group(1):
                        if ch in "([":
                            dep += 1
                            cur_p.append(ch)
                        elif ch in ")]":
                            dep = max(0, dep - 1)
                            cur_p.append(ch)
                        elif ch == "," and dep == 0:
                            parts.append("".join(cur_p))
                            cur_p = []
                        else:
                            cur_p.append(ch)
                    parts.append("".join(cur_p))
                    for part in parts:
                        ps = part.strip()
                        if re.search(r"(?:<=|>=|<|>)", ps) and _def_call_re.search(ps):
                            bad_cl = ps
                            break
        cl_note = f" (offending clause: `{bad_cl}`)" if bad_cl else ""
        return (
            f"hint: `invariant` and `join invariant` can only equate a `spec fn` call (`v == f(...)` or `f(...) == K`), "
            f"not compare it with `<`, `<=`, `>`, or `>=`{cl_note} — bind a local variable `let v = ...` and keep `invariant v == f(...)` plus `v < bound`"
        )
    if "lt or ge is expected" in reason:
        return (
            "hint: proof-item mismatch — the verifier expected an ordering decision (`lt` or `ge`) at this obligation phase; "
            "check the reported function/site and ensure the ordered comparison or loop/return facts decide the branch"
        )
    if "a called function is given a run of bytes that is not one this function was given, whole" in reason:
        return (
            "hint: this callee requires a whole read-only buffer passed in from the caller's entry contract "
            "(not a sub-slice or local stack buffer filled by stores/`inline fn`); pass the entry buffer whole, "
            "or give the callee a fixed-size `&[u8; N]` / `&Struct` parameter and materialize local storage through a plain contracted `fn` (not `inline fn`)"
        )
    if "a called function is given a run of bytes that is no part of a run of bytes this function was given" in reason:
        return (
            "hint: a read-only input must come from an entry buffer or a local array/struct filled by a plain contracted `fn` call "
            "(direct field/element stores and `inline fn` templates do NOT establish a local buffer run). "
            "For local storage, the callee also needs a fixed-size parameter `&[u8; N]` / `&Struct` of the same byte size, disjoint from its output."
        )
    if "a place says what is written of what is no run given to write" in reason:
        return (
            "hint: `invariant out[0..i] == ...` applies only to a writable contract `&out` parameter, not a local stack array; "
            "fill a local array via a byte-ensuring helper call (`ensures out == f(...)`) or `unroll`"
        )
    if "a list is expected" in reason:
        return _unwritten_list_hint(info, contract, row)
    if "bytes of the frame that are not known words" in reason:
        loops = (info.get("hl_meta") or {}).get("loops") if (info and isinstance(info.get("hl_meta"), dict)) else []
        if loops:
            lp_lns = ", ".join(str(ln) for ln in sorted({lp["line"] for lp in loops}))
            return (
                f"hint: a stack `buf` written before runtime loop (line {lp_lns}) is forgotten when the loop header generalizes its frame; "
                f"use `unroll` on fixed-count loops (e.g. `unroll r in 0..7 {{ ... }}`) so frame words stay known across iterations, "
                f"or initialize/reload the `buf` inside the loop"
            )
        if is_hl and _fn_has_join(info):
            return (
                "hint: a vector `frame var` (or stack `buf` words) written before a `join` is forgotten at the `join` — "
                "scalar `u64`/`u8` `frame var`s survive `join`, a vector does not (in a stack slot or in a register): "
                "load or compute the vector after the `join`, or move the `join` after the last use of it"
            )
        return (
            "hint: reading a `u32x4` vector from a stack `buf` requires 32-bit word writes at that offset — "
            "scalar `buf.u64(off) := x` on a plain `u64` parameter and vector `buf.u32x4(off)` are tracked separately "
            "(use `vec.pack_u64x2(lo, hi)` from `std/vec.ode` to build a `u32x4` from scalars, or write `buf.u32x4(off)` directly)"
        )
    if "a part of a list: not here yet" in reason:
        return (
            "hint: non-prefix list slices `f(...)[lo..hi]` with `lo != 0` are not supported in `invariant`; "
            "use a prefix slice `out[0..i] == f(...)[0..i]` (or `out[0..i] == [expr for j in 0..i]`) or rewrite the tail as a recursive `spec fn(..., i)`"
        )
    if "have initialized stack slots" in reason or "a stack slot is not initialized" in reason:
        if is_hl:
            return (
                "hint: a clause of this loop or `join` names a `frame var` that is not written on every path before it "
                "(one declared inside the loop's body, or in one branch of an `if`) — declare it, with a first value, before the loop or the `if`"
            )
        return "hint: a place may name only stack slots that every path to it has written"
    if "a read of the frame where nothing was written" in reason:
        if _fn_has_join(info):
            if is_hl:
                return (
                    "hint: a `frame var` read after a `join` must be written on every path that reaches the `join` "
                    "(a slot written in only one branch is dropped there) — write it before the `if`, or move `join` after reading it"
                )
            return (
                "hint: a join `place` without `decreases` clears frame slots holding values introduced after the enclosing loop head — "
                "keep values read after the join in registers, or move the join after reading them"
            )
        return (
            "hint: stack slots must be written before reading (with matching offset within bounds of the frame)"
        )
    if "a number is expected (or a use of a definition whose value is held)" in reason:
        if _fn_has_join(info):
            if is_hl:
                return (
                    "hint: a specification call inside an `if`/`+` had no held value — "
                    "`join invariant ...` drops earlier held helper-call results unless restated in `invariant` "
                    "(straight-line `if ... { return ... }` guards with no `else` merge need no `join`)"
                )
            return (
                "hint: a specification call inside an `if`/`+` had no held value — "
                "a join `place` drops earlier held helper-call results unless restated in the `place` block"
            )
        return (
            "hint: a specification call inside an `if`/`+` had no held value; "
            "call a helper `fn` whose `ensures result == ...` matches that exact spec call before using its result"
        )
    if "the frame does not hold what it held on first coming there" in reason:
        return (
            "hint: a `frame` local declared before a `while` loop cannot be overwritten inside the loop body; "
            "declare loop-local `frame` temporaries *inside* the `while` body (or keep loop-carried state in register `var`s)"
        )
    if "bytes at a place of a run that is no number" in reason:
        return (
            "hint: vector loads/stores (`.u32x4`, `.u32x16`) require a constant byte offset divisible by 4/16 "
            "(not a runtime loop index); use scalar `.u64`/`.u32`/`[i]` stores in runtime-offset loops, "
            "or `unroll i in 0..N` so fixed vector offsets fold to constants"
        )
    if re.search(r"bytes that are not (a|two|four|sixteen) words? of the run", reason):
        return _fixed_count_hint(contract, None)
    if "no proof rule for this AND mask" in reason:
        return (
            "hint: constant scalar `&` masks must be a contiguous bitmask (such as `0xFF`, `0xFFFF`, `0xFF00`, or `0`); "
            "for non-contiguous masks on symbolic inputs, pass a parameter or use `u32x4` vector operations"
        )
    if ("what a place says is written is said by the use of a definition" in reason
            or "a place says what is written by what is no list made thing by thing from 0 on" in reason):
        return (
            "hint: for `invariant out[0..i] == f(args)[0..i]`, use a `spec fn` whose body "
            "is a list `[expr for j in 0..N]` with a constant length."
        )
    if "the specification's words are not followed on the terms the function made" in reason:
        sx = _find_shift_xor_rotate_line(info, row)
        if sx is not None:
            sx_ln, sx_expr = sx
            return (
                f"hint: line {sx_ln} uses shift-XOR `{sx_expr}` for a 32-bit rotation — "
                f"the word verifier recognizes `|` (OR) or `vec.rotl32`/`vec.rotr32` from `std/vec.ode`, NOT `^` (XOR); replace `^` with `|`"
            )
        return (
            "hint: a 32-bit word required by `bytes_of(...)` was not found in the verifier's word table "
            "(check that every input word is extracted from `u32x4`/`u64`/`word`/`counter` inputs and combined in the same order as the specification)"
        )
    if reason.lstrip().startswith("need held"):
        return (
            "hint: compare the arguments at this proof step. If a call result should be available, "
            "check the helper's `ensures` and the loop's `invariant`."
        )
    if "has a `requires` the verifier in Lean does not read yet" in reason:
        return (
            "hint: contract `requires` accepts linear bounds/equalities on numeric parameters (`a <= b`, `a + k <= n`), "
            "`aligned(x, A)` (use `aligned(x, 4)` instead of `x % 4 == 0`), and `disjoint(a, b, G)` — "
            "it does not accept `spec fn` calls, `||` disjunctions, `%`, or non-linear expressions (make private helpers total over inputs)"
        )
    if "an or of two vector registers that is no turn of each word" in reason:
        return (
            "hint: vector bitwise `|` only proves 32-bit rotates (`(v >> k) | (v << (32 - k))` or `vec.rotr32(v, k)` from `std/vec.ode`); "
            "to merge lanes from two `u32x4` vectors, use `blend32(a, b, mask)` or `shufps(a, b, imm)` instead of `(a & mask) | (b & mask)`"
        )
    if "a list written out where a number or a use of a definition is expected" in reason:
        return (
            "hint: `invariant out[..i] == ...` / `ensures out == ...` expects a named `spec fn` call (`f(args)`), not an inline `[ ... for ... ]` list literal — "
            "define `spec fn f(args) -> [u8; N] { [ expr for i in 0..N ] }` and call `f(args)`"
        )
    if "a byte of the run is not known written" in reason:
        m_run = re.search(r"\(run\s+([A-Za-z_]\w*),\s*offset\s+(\d+),\s*phase\s+([^)]+)\)", reason)
        rnm = m_run.group(1) if m_run else "out"
        m_nth = re.fullmatch(r"a(\d+)", rnm)
        c_args = [arg for arg in (_cget(contract, "args") or ()) if isinstance(arg, (tuple, list)) and len(arg) == 2]
        if m_nth and rnm not in [arg[0] for arg in c_args] and int(m_nth.group(1)) < len(c_args):
            rnm = c_args[int(m_nth.group(1))][0]
        off_s = m_run.group(2) if m_run else "0"
        phase_s = m_run.group(3).strip() if m_run else ""
        if is_hl and phase_s == "ensures-return":
            srcs = [str(r.get("hl_src") or "") for r in (info.get("line_map") or ()) if r.get("hl_src")]
            has_wide = any(re.search(rf"\b{re.escape(rnm)}\.u(?:32|64)\s*\(", s) and ":=" in s for s in srcs)
            has_byte = any(re.search(rf"\b{re.escape(rnm)}\s*\[", s) and ":=" in s for s in srcs)
            has_call_out = any(re.search(rf"\([^)]*\b{re.escape(rnm)}\b", s) for s in srcs)
            loops = (info.get("hl_meta") or {}).get("loops") or []
            has_writes_lp = any(lp.get("writes") for lp in loops)
            if has_wide and not has_byte and not has_writes_lp:
                return (
                    f"hint: at `ensures {rnm} == ...` return (offset {off_s}), verify that `{rnm}.u32(...)` / `{rnm}.u64(...)` "
                    f"stores cover offset {off_s} on this path (and note that `&mut` runs record aligned wide stores in word mode rather than byte mode)"
                )
            if not has_wide and not has_byte and not has_call_out:
                return (
                    f"hint: at `ensures {rnm} == ...` return (offset {off_s}), no store or byte-ensuring call writes `{rnm}` on this path — "
                    f"store every required byte of `{rnm}` before returning"
                )
            if loops and not has_writes_lp:
                return (
                    f"hint: at `ensures {rnm} == ...` return (offset {off_s}), if a loop writes `{rnm}`, give it "
                    f"`invariant {rnm}[0..j] == f(...)[0..j]` so its written range carries out of the loop "
                    f"(read-only loops preserve prior output writes natively; `join invariant` preserves writes from the enclosing scope)"
                )
            if has_writes_lp:
                def _writes_for_run(w_str):
                    return bool(re.match(rf"^\s*{re.escape(rnm)}\s*\[", str(w_str)))
                w_for_run = [lp for lp in loops if any(_writes_for_run(w) for w in (lp.get("writes") or ()))]
                if w_for_run:
                    last_w_ln = max(lp["line"] for lp in w_for_run)
                    other_writes_after = [
                        lp for lp in loops
                        if lp["line"] > last_w_ln
                        and bool(lp.get("writes"))
                        and not any(_writes_for_run(w) for w in (lp.get("writes") or ()))
                    ]
                    if other_writes_after:
                        ln_s = ", ".join(str(lp["line"]) for lp in other_writes_after[:4])
                        return (
                            f"hint: at `ensures {rnm} == ...` return (offset {off_s}), inspect loop at line {ln_s} — "
                            f"a later loop with an output-prefix invariant for another run replaces the active `{rnm}` output range"
                        )
        return (
            f"hint: `{rnm}` offset {off_s} is not known written at this `{phase_s or 'place'}` — "
            f"every required byte must be stored before reaching the loop head or `return` "
            f"(check for off-by-one loop strides, missing trailing bytes, or straight-line stores written before a `join`)"
        )
    if "definitions opened one inside another, too many deep" in reason:
        return (
            "hint: nested `spec fn` opening exceeded depth — factor the inner `spec fn` into a small checked helper `fn` "
            "whose `ensures result == ...` matches it so callers use its contract directly, or state `invariant v == spec_fn(...)` "
            "on a loop so the loop keeps pre-computed values abstract instead of opening outer `spec fn`s"
        )
    if "what a called function's contract says of its arguments is not followed" in reason:
        return (
            "hint: a callee's `ensures out == g(args...)` requires every argument of `g` to be a plain parameter "
            "or linear expression (not a nested `spec fn` call like `g(f(...), ...)`) and all callee preconditions to match; "
            "if `g` takes nested `spec fn` calls, wrap the composition in one top-level `spec fn` passing simple arguments"
        )
    if "a byte of what is no run of bytes" in reason:
        return (
            "hint: byte-index syntax `X[i]` expects a byte slice/array, not a list-valued `spec fn` call like `f(...)[i]` — "
            "call a scalar element `spec fn` directly in `invariant`/`ensures`, or pass the whole-list `spec fn` in `invariant out[.. i] == f(...)`"
        )
    if "no rule for >>" in reason or "no rule for <<" in reason:
        return (
            "hint: in specification expressions (`spec fn`, `requires`, `invariant`, `ensures`), bit shifts `>>`/`<<` apply only to "
            "word values (not exact `nat`/`int` — use power-of-two `/ 2^k` and `* 2^k` on `nat`); "
            "in runtime code, `>>`/`<<` require a constant shift count in `0..63`"
        )
    if "prover resource limit reached" in reason or "symbolic state grew past" in reason:
        return (
            "hint: straight-line unrolling or chained branches exceeded the linear-fact cap (`ODE_PROVE_MAX_FACTS`, default 1600) — "
            "factor repeated steps into a checked helper `fn`, replace large `unroll` blocks with a runtime `for` loop + `invariant`, "
            "or insert `join invariant ...` merge points (set `ODE_PROVE_MAX_FACTS=0` only when large straight-line unrolling genuinely needs more facts)"
        )
    return None


def _compile_error_hint(err):
    """Produce a concise, table-driven fix hint for Ode compile / place-syntax errors (zero drift)."""
    if "no `fn` definitions" in err:
        return "hint: give the function a contract and a body, for example `fn id(x: u64) -> u64 ensures result == x { return x }`"
    if "not a number: &" in err:
        return "hint: use `REG := &field` (or `frame.<field>` for the byte offset) to reference a stack-frame field"
    if "a contract says `stack` once" in err:
        return "hint: declare `stack(N)` only once on the function contract"
    if "is not one expression" in err:
        return "hint: give one expression on each side of `==`, for example `invariant out[0..i] == pad16(src)[0..i]`"
    # Live table lookup directly from x86.tab / arm64.tab whenever an instruction fails to match.
    if "no way in x86.tab writes" in err:
        mi = re.search(r"'I':\s*(-?\d+)", err)
        if mi:
            ival = int(mi.group(1))
            if ival < -(1 << 31) or ival >= (1 << 31):
                return (f"hint: x86-64 immediate {ival} exceeds signed 32-bit range (-2^31..2^31-1); "
                        f"load large 64-bit constants into a register with `mov r, K` (or shift + add) before comparing/adding")
    target = "arm64" if "arm64.tab" in err else ("x86_64" if "x86.tab" in err else None)
    if target is not None:
        m = re.search(r"`([A-Za-z][A-Za-z0-9.]*)\b[^`]*`:", err)
        if m:
            mn = m.group(1)
            import odec
            asm_mod = odec._asm_mod(target)
            forms = asm_mod.forms_for(mn)
            tab_name = "arm64.tab" if target == "arm64" else "x86.tab"
            if forms:
                return f"hint: supported `{mn}` forms in {tab_name}: " + "; ".join(forms[:8])
            avail = sorted({r.asm.split()[0] for r in (asm_mod.ROWS if target == "arm64" else [v[0] for v in asm_mod.ROWS.values()]) if r.asm != "-"})
            return f"hint: `{mn}` is not in {tab_name} (available mnemonics: {', '.join(avail[:24])})"
    return None


def _parse_obligation_meta(reason):
    """Strip and parse an optional `obligation ...` line emitted by `odeprove --locate`."""
    if not reason or "obligation " not in reason:
        return reason, None
    kept = []
    ob = None
    for ln in reason.splitlines():
        m = re.match(r"^\s*obligation\s+(\S+)\s*(.*)$", ln)
        if m:
            phase = m.group(1)
            rest = m.group(2).strip()
            toks = rest.split()
            kind = toks[0] if toks and "=" not in toks[0] else ""
            kv = {}
            for tok in (toks[1:] if kind else toks):
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    kv[k] = v
            ob = {"phase": phase, "kind": kind}
            if "idx" in kv and kv["idx"].isdigit():
                ob["idx"] = int(kv["idx"])
            if "pc" in kv and kv["pc"].isdigit():
                ob["pc"] = int(kv["pc"])
            if "run" in kv:
                ob["run"] = kv["run"]
            if "offset" in kv:
                ob["offset"] = kv["offset"]
            if kv.get('unfold'):
                ob['definitions'] = kv['unfold'].split('->')
            continue
        kept.append(ln)
    return "\n".join(kept), ob


def _obligation_site_notes(reason, target, info, row, arith, contract=None, obligation=None):
    """Identify the exact obligation site from `odeprove --locate` metadata (or PC fallback):
    loop entry vs back-edge clause, join merge clause, `ensures` exit, or call site."""
    if not info or not isinstance(info.get("hl_meta"), dict):
        if obligation and obligation.get("phase") == "ensures-return":
            rnm = obligation.get("run") or "out"
            off = obligation.get("offset")
            pos = ", symbolic offset" if off == "symbolic" else (f", byte offset {off}" if off is not None else "")
            return [f"  obligation site: ensures-return (run `{rnm}`{pos})"]
        if obligation and obligation.get("phase") == "returns":
            return ["  obligation site: function return (`ensures result == ...`)"]
        return []
    loops = info["hl_meta"].get("loops") or []
    joins = info["hl_meta"].get("joins") or []
    asm_s = (row.get("asm") or "").strip() if row else ""
    notes = []
    base_regs = len(REG_NAMES_ARM if target == "arm64" else REG_NAMES_X86) + 1

    def _find_loop_by_label(lbl):
        for lp in loops:
            if lp.get("head_lbl") == lbl:
                return lp
        return None

    def _line_for_pc(pc_val):
        if pc_val is None:
            return row.get("line") if row else None
        lmap = info.get("line_map") or []
        exact = next((r for r in lmap if r.get("pc") == pc_val), None)
        if exact is not None:
            return exact.get("line")
        before = [r for r in lmap if r.get("pc", 10**9) <= pc_val]
        return before[-1].get("line") if before else (row.get("line") if row else None)

    def _fmt_place_fact(rec, idx):
        pfs = rec.get("place_facts") or []
        if idx is not None and 0 <= idx < len(pfs):
            orig, txt = pfs[idx]
            lbl = {
                "maintains": "`invariant`",
                "inherited": "inherited outer fact",
                "for_bound": "`for`-loop bound",
                "type_bound": "type range bound",
            }.get(orig, "clause")
            return f"{lbl} `{txt}`"
        return None

    def _fmt_loop_clauses(lp):
        if _place_context(info, row):
            return ''  # rendered below with inherited facts and type bounds
        bits = []
        if lp.get("maintains"):
            bits.append("invariant " + ", ".join(lp["maintains"][:10]))
        if lp.get("writes"):
            bits.append("invariant " + ", ".join(str(w) for w in lp["writes"][:6]))
        if lp.get("decreases"):
            bits.append(f"decreases {lp['decreases']}")
        return "; ".join(bits)

    if obligation:
        ph = obligation.get("phase")
        okind = obligation.get("kind")
        ob_ln = _line_for_pc(obligation.get("pc"))
        if ph in ("loop-entry", "loop-back-edge"):
            lp = next((x for x in loops if x.get("line") == ob_ln), None)
            if lp is None and row is not None:
                lp = next((x for x in loops if x.get("line") == row.get("line")), None)
            if lp is None and asm_s:
                m_j = re.match(r"^(?:jmp|b)\s+(@(?:while|for)_\d+)\b", asm_s)
                if m_j:
                    lp = _find_loop_by_label(m_j.group(1))
            lp_desc = f"`{lp['kind']}` loop at line {lp['line']}" if lp else (f"loop at line {ob_ln}" if ob_ln else "loop")
            ph_txt = "loop entry (before iteration 0)" if ph == "loop-entry" else "loop back-edge (after one iteration)"
            if okind == "assume":
                clause = (_fmt_place_fact(lp, obligation.get("idx")) if lp else None) or "the invariant"
                notes.append(f"  obligation site: loop head of {lp_desc} — while assuming {clause}")
                notes.append("  The loop guard has not run yet. Each invariant clause can use only the facts already in scope.")
            elif okind == "maintains":
                cl_s = _fmt_place_fact(lp, obligation.get("idx")) if lp else None
                if cl_s:
                    notes.append(f"  obligation site: {ph_txt} of {lp_desc} — failed on {cl_s}")
                else:
                    notes.append(f"  obligation site: {ph_txt} of {lp_desc} (`invariant` clause)")
            elif okind in ("writes", "byte"):
                rnm = obligation.get("run")
                off = obligation.get("offset")
                if rnm and off == "symbolic":
                    pos = f" (run `{rnm}`, symbolic offset)"
                elif rnm and off is not None:
                    pos = f" (run `{rnm}`, byte offset {off})"
                else:
                    pos = ""
                w_txt = "; ".join(lp.get("writes") or ()) if lp else ""
                w_suf = f" — `invariant {w_txt}`" if w_txt else ""
                notes.append(f"  obligation site: {ph_txt} output check of {lp_desc}{pos}{w_suf}")
            elif okind == "decreases":
                dec_s = f"`decreases {lp.get('decreases')}`" if (lp and lp.get("decreases")) else "`decreases`"
                verb = "must be >= 0 at entry" if ph == "loop-entry" else "did not strictly drop"
                notes.append(f"  obligation site: {ph_txt} of {lp_desc} — {dec_s} {verb}")
            elif okind == "lanes":
                notes.append(f"  obligation site: {ph_txt} vector-register check of {lp_desc}")
            elif okind == "cells":
                notes.append(f"  obligation site: {ph_txt} stack-cell check of {lp_desc}")
            elif okind == "vec-init":
                notes.append(f"  obligation site: {ph_txt} vector initialization check of {lp_desc}")
            elif okind == "frame-init":
                notes.append(f"  obligation site: {ph_txt} stack-slot initialization check of {lp_desc}")
            else:
                notes.append(f"  obligation site: {ph_txt} of {lp_desc}")
            if lp:
                cl = _fmt_loop_clauses(lp)
                if cl and okind not in ("assume", "maintains", "lanes", "cells", "vec-init", "frame-init"):
                    notes.append(f"  loop clauses (line {lp['line']}): {cl}")
                has_inner = any(
                    x is not lp and lp["line"] < x["line"] <= lp.get("end_line", lp["line"])
                    for x in loops
                )
                if has_inner and ph == "loop-back-edge":
                    notes.append(
                        f"  nested-loop note: facts established before an inner loop inside line {lp['line']} "
                        f"do not survive across it unless carried in the inner loop's `invariant` "
                        f"(or factored into a small contracted helper `fn`)"
                    )
            return notes
        if ph in ("join-entry", "join-merge"):
            jn = next((x for x in joins if x.get("line") == ob_ln or x.get("inst_line") == ob_ln), None)
            jn_desc = f"`join` at line {jn['line']}" if jn else (f"`join` at line {ob_ln}" if ob_ln else "`join`")
            ph_txt = "first arrival at" if ph == "join-entry" else "branch merge into"
            cl_s = _fmt_place_fact(jn, obligation.get("idx")) if jn and okind in ("maintains", "assume") else None
            if okind == "assume":
                clause = cl_s or "the invariant"
                notes.append(f"  obligation site: {jn_desc} — while assuming {clause} after merging paths")
            elif cl_s:
                notes.append(f"  obligation site: {ph_txt} {jn_desc} — failed on {cl_s}")
            elif okind in ("writes", "byte"):
                rnm = obligation.get("run")
                off = obligation.get("offset")
                pos = f" (run `{rnm}`, symbolic offset)" if (rnm and off == "symbolic") else (f" (run `{rnm}`, byte offset {off})" if (rnm and off is not None) else "")
                notes.append(f"  obligation site: {ph_txt} {jn_desc} (output check{pos})")
            elif okind == "lanes":
                notes.append(f"  obligation site: {ph_txt} {jn_desc} (vector-register check)")
            elif okind == "cells":
                notes.append(f"  obligation site: {ph_txt} {jn_desc} (stack-cell check)")
            elif okind == "frame-init":
                notes.append(f"  obligation site: {ph_txt} {jn_desc} (stack-slot initialization check)")
            else:
                notes.append(f"  obligation site: {ph_txt} {jn_desc}")
            return notes
        if ph == "check":
            loc = f" at line {ob_ln}" if ob_ln else ""
            notes.append(f"  obligation site: `check` assertion{loc}")
            return notes
        if ph == "ensures-return":
            rnm = obligation.get("run") or "out"
            m_nth = re.fullmatch(r"a(\d+)", rnm)
            c_args = [arg for arg in (_cget(contract, "args") or ()) if isinstance(arg, (tuple, list)) and len(arg) == 2]
            if m_nth and rnm not in [arg[0] for arg in c_args] and int(m_nth.group(1)) < len(c_args):
                rnm = c_args[int(m_nth.group(1))][0]
            off = obligation.get("offset")
            pos = ", symbolic offset" if off == "symbolic" else (f", byte offset {off}" if off is not None else "")
            notes.append(f"  obligation site: `ensures {rnm} == ...` at function return (run `{rnm}`{pos})")
            return notes
        if ph == "returns":
            notes.append("  obligation site: function return (`ensures result == ...`)")
            return notes

    if not row:
        return []

    def _goal_uses_post_entry_vars():
        raw_g = (arith or {}).get("raw_goals") or []
        return any(
            any(a != 0 and i >= base_regs for i, a in enumerate(g[1:]))
            for g in raw_g
        )

    def _emit_backedge(lp):
        clause_names = ["`invariant`"]
        if lp.get("writes"):
            clause_names.append("the output prefix")
        clause_names.append("strictly drop `decreases`")
        if len(clause_names) == 3:
            need_s = f"preserve {clause_names[0]}/{clause_names[1]} or {clause_names[2]}"
        else:
            need_s = f"preserve {clause_names[0]} or {clause_names[1]}"
        notes.append(
            f"  obligation site: loop back-edge -> `{lp['kind']}` loop at line {lp['line']} "
            f"(entry succeeded; one iteration failed to {need_s})"
        )
        cl = _fmt_loop_clauses(lp)
        if cl:
            notes.append(f"  loop clauses (line {lp['line']}): {cl}")
        if arith and arith.get("kind") == "entail":
            matched_mc = []
            for g in (arith.get("goals") or ()):
                m_le = re.search(r"<=\s*(\d+)\s*$", g)
                if m_le:
                    b = int(m_le.group(1))
                    m_var = re.match(r"^[a-z0-9]+\(([A-Za-z_]\w*)\)", g)
                    g_var = m_var.group(1) if m_var else None
                    cands = []
                    for mc in (lp.get("maintains") or ()):
                        if re.search(rf"<\s*{b + 1}\b|<=\s*{b}\b", mc) or (b >= 4 and re.search(rf"<\s*{b + 2}\b|<=\s*{b + 1}\b", mc)):
                            if g_var is None or re.search(rf"\b{re.escape(g_var)}\b", mc):
                                if mc not in cands:
                                    cands.append(mc)
                    for mc in cands:
                        if mc not in matched_mc:
                            matched_mc.append(mc)
            if matched_mc:
                shown = ", ".join(f"`{mc}`" for mc in matched_mc[:6])
                notes.append(
                    f"  matching invariant clause(s): {shown} "
                    f"(check whether the loop body increments past this bound by 1)"
                )
            notes.append(
                "  loop check: if `invariant` states a fixed global cap (e.g. `acc <= MAX`), replace it with an inductive bound "
                "scaling with the loop index (`acc <= K * i`), or fix an off-by-one exit bound (e.g. `4*g <= n`, not `4*g + 4 <= n`)"
            )

    # 1. Loop back-edge via explicit backward jump instruction (`jmp @while_1` / `b @for_2`)
    m_jmp = re.match(r"^(?:jmp|b)\s+(@(?:while|for)_\d+)\b", asm_s)
    if m_jmp:
        lp = _find_loop_by_label(m_jmp.group(1))
        if lp is not None:
            _emit_backedge(lp)
            return notes

    # 2. Loop header PC (where `odeprove --locate` reports both loop-entry and loop-back-edge place obligations)
    if loops:
        matching_lp = next((lp for lp in loops if lp.get("line") == row.get("line")), None)
        if matching_lp is not None and not re.match(r"^(?:jmp|b)\s+", asm_s):
            if "does not drop" in reason:
                notes.append(
                    f"  obligation site: loop back-edge (`{matching_lp['kind']}` loop at line {matching_lp['line']}: "
                    f"`decreases {matching_lp.get('decreases') or '?'}` did not strictly drop)"
                )
                return notes
            if "at the place" in reason or (arith and arith.get("kind") in ("entail", "compare", "below")):
                has_inner_loop = any(
                    lp is not matching_lp
                    and matching_lp["line"] < lp["line"] <= matching_lp.get("end_line", matching_lp["line"])
                    for lp in loops
                )
                has_maint = bool(matching_lp.get("maintains"))
                has_writes = bool(matching_lp.get("writes"))
                if _goal_uses_post_entry_vars():
                    _emit_backedge(matching_lp)
                elif has_writes and not has_maint:
                    notes.append(
                        f"  obligation site: loop header (`{matching_lp['kind']}` loop at line {matching_lp['line']}; "
                        f"phase not identified from PC alone — check output invariant (entry or back-edge))"
                    )
                    cl = _fmt_loop_clauses(matching_lp)
                    if cl:
                        notes.append(f"  loop clauses (line {matching_lp['line']}): {cl}")
                else:
                    notes.append(
                        f"  obligation site: loop header (`{matching_lp['kind']}` loop at line {matching_lp['line']}; "
                        f"phase not identified from PC alone — check entry and back-edge of every clause below on all incoming paths)"
                    )
                    cl = _fmt_loop_clauses(matching_lp)
                    if cl:
                        notes.append(f"  loop clauses (line {matching_lp['line']}): {cl}")
                if has_inner_loop:
                    notes.append(
                        f"  nested-loop note: facts established before an inner loop inside line {matching_lp['line']} "
                        f"do not survive across it unless carried in the inner loop's `invariant` "
                        f"(or factored into a small contracted helper `fn`)"
                    )
                return notes

    # 3. Return site: distinguish explicit early `return` inside a loop body from function return after a loop
    # (an implicit epilogue `ret` inherits the last statement's line number inside the loop body, NOT an early return!)
    if asm_s == "ret" and loops:
        ret_line = row.get("line")
        src_txt = (row.get("hl_src") or "").strip()
        is_explicit_ret = bool(re.search(r"\breturn\b", src_txt))
        enclosing = [
            lp for lp in loops
            if is_explicit_ret and ret_line is not None and lp["line"] <= ret_line <= lp.get("end_line", lp["line"])
        ]
        if enclosing:
            lp_in = max(enclosing, key=lambda lp: lp["line"])
            notes.append(
                f"  obligation site: early return inside `{lp_in['kind']}` loop (lines {lp_in['line']}..{lp_in.get('end_line', lp_in['line'])}) — "
                f"check branch guards and loop `invariant`"
            )
            cl = _fmt_loop_clauses(lp_in)
            if cl:
                notes.append(f"  loop clauses (line {lp_in['line']}): {cl}")
            if is_explicit_ret:
                ak = (arith or {}).get("kind") if isinstance(arith, dict) else None
                if ak in ("compare", "below"):
                    notes.append(
                        f"  early-return check: at this early `{src_txt}`, branch on the matching specification condition first "
                        f"(or move this guard inside each branch) if the specification tests another condition before this guard"
                    )
                else:
                    notes.append(
                        f"  early-return check: at this early `{src_txt}`, the specification may step onward "
                        f"to the next loop state rather than return the same value — check whether the guard "
                        f"on this return rejects inputs the specification still steps through "
                        f"(for example, a bound on the next index that the contract's `requires` still allows)"
                    )
            if contract is not None:
                ret_txt = str(_cget(contract, "returns") or "")
                if "(" in ret_txt and not any("(" in m for m in (lp_in.get("maintains") or ())):
                    notes.append(
                        f"  missing progress relation: loop at line {lp_in['line']} has no specification equation "
                        f"in `invariant` linking loop state to the contract's `ensures result == ...` "
                        f"(add e.g. `invariant spec(start) == spec(cur)` so early and final returns follow)"
                    )
            return notes
        prior = [
            lp for lp in loops
            if ret_line is None or ret_line > lp.get("end_line", lp["line"]) or not is_explicit_ret
        ]
        if prior:
            lp_lns = ", ".join(str(ln) for ln in sorted({lp["line"] for lp in prior}))
            lacks_progress = [
                lp for lp in prior
                if not any("==" in m and "(" in m for m in (lp.get("maintains") or ()))
                and not lp.get("writes")
            ]
            notes.append(
                f"  obligation site: function return (after loop at line {lp_lns} — only loop `invariant` facts survive after a loop)"
            )
            if lacks_progress and "a byte of the run is not known written" not in reason:
                lp0 = lacks_progress[0]
                notes.append(
                    f"  missing progress relation: loop at line {lp0['line']} bounds counters/accumulators without linking them to the "
                    f"contract's `ensures` spec (add e.g. `invariant spec(start) == spec(cur)` so the return value follows at loop exit)"
                )
            return notes

    # 3b. Implicit function exit `ret` when there are no loops (lowered `ret` inherits the final statement's line)
    if asm_s == "ret" and not loops:
        src_txt = (row.get("hl_src") or "").strip()
        if src_txt and not re.search(r"\breturn\b", src_txt):
            notes.append(
                "  obligation site: function exit (checking contract `ensures`; implicit `ret` is attached to the final statement above)"
            )
            return notes

    # 4. Call-site obligation (`call`/`bl`)
    called = _called(asm_s)
    if called and arith and arith.get("kind") == "entail":
        fsz = _local_frame_bytes(info)
        notes.append(
            f"  obligation site: call to `{called}` (caller local frame: {fsz} B; check callee `requires` and remaining `stack` budget)"
        )
        return notes

    return notes


def _demangle_module_names(text, info=None):
    """Replace internal module-flattening prefixes (`m1__foo`, `m2__bar`) in diagnostic output
    with readable `alias.name` from `pretty_names` (or bare `name` if no alias table is attached)."""
    if not text or not re.search(r"\bm\d+__", text):
        return text
    pretty = {}
    if isinstance(info, dict):
        if isinstance(info.get("pretty_names"), dict):
            pretty.update(info["pretty_names"])
        hm = info.get("hl_meta")
        if isinstance(hm, dict) and isinstance(hm.get("pretty_names"), dict):
            pretty.update(hm["pretty_names"])
    if pretty:
        keys = sorted(pretty.keys(), key=len, reverse=True)
        pat = re.compile(r"\b(" + "|".join(re.escape(k) for k in keys) + r")\b")
        text = pat.sub(lambda m: pretty[m.group(1)], text)
    return re.sub(r"\bm\d+__([A-Za-z_][A-Za-z0-9_]*)\b", r"\1", text)


def format_source_diagnostic(compiled_by_sym, pc, fn_sym, reason, target="x86-64", contract=None, spec_text=None,
                             *, search_limited=False):
    """Translate a verifier refusal `(fn_sym, pc, reason)` into source file, line, reg names, frame fields,
    decoded arithmetic inequalities, and an actionable hint."""
    out = []
    reason, obligation = _parse_obligation_meta(reason)
    info = compiled_by_sym.get(fn_sym) if fn_sym else None
    row = None
    if info is not None and pc is not None:
        row = next((r for r in info["line_map"] if r["pc"] == pc), None)
        if row is None:
            before = [r for r in info["line_map"] if r["pc"] <= pc]
            row = before[-1] if before else None
        if row is not None:
            rel = os.path.relpath(row["file"], ROOT) if row["file"].startswith(ROOT) else row["file"]
            # A join emits no instruction. Its PC names the instruction after
            # it, not the statement whose invariant is being read.
            join = None
            if obligation and obligation["phase"] in ("join-entry", "join-merge"):
                joins = (info.get("hl_meta") or {}).get("joins") or ()
                join = next((j for j in joins if j.get("inst_line") == row["line"]), None)
            line = join["line"] if join else row["line"]
            out.append(f"refused in {fn_sym} ({rel}:{line}, pc +0x{pc:x}):")
            if join is None and row.get("hl_src"):
                out.append(f"  {row['line']:4d} | {row['hl_src']}")
                out.append(f"       | lowered: {row['asm']}")
            elif join is None:
                out.append(f"  {row['line']:4d} | {row['typed']}")
                if row["asm"] != row["typed"]:
                    out.append(f"       | expanded: {row['asm']}")
            if isinstance(info.get("hl_meta"), dict) and info["hl_meta"].get("var_map"):
                user_vm = [
                    f"{vnm}={vloc}" for vnm, _role, vloc, _note in info["hl_meta"]["var_map"]
                    if not vnm.startswith("__inl_") and "$" not in vnm
                ]
                if user_vm:
                    shown_vm = user_vm[:20]
                    tail_vm = f", ... (+{len(user_vm) - 20} more)" if len(user_vm) > 20 else ""
                    out.append(f"  vars:  {', '.join(shown_vm)}{tail_vm}")
            elif info["regs"]:
                inv = ", ".join(f"{reg}={name}" for name, reg in info["regs"].items())
                out.append(f"  regs:  {inv}")
            if info["frame"]:
                flds = ", ".join(f"{f['name']}@sp+{f['offset']}({f['bytes']}B)" for f in info["frame"]["fields"])
                out.append(f"  frame: {info['frame']['size']} B ({flds})")
        else:
            out.append(f"refused in {fn_sym} (pc +0x{pc:x}):")
    elif fn_sym:
        out.append(f"refused in {fn_sym}:")
    else:
        out.append("refused:")
    if search_limited:
        out.append('  Search limit reached. This is a selected proof step, not evidence that a fact is missing.')
    arith = parse_arithmetic_need(reason, target, info, contract)
    site_notes = _obligation_site_notes(reason, target, info, row, arith, contract=contract, obligation=obligation)
    if site_notes:
        out.extend(site_notes)
    if obligation and obligation.get('definitions'):
        out.append('  Definition path: ' + ' -> '.join(obligation['definitions']))
    raw_lines = reason.strip().splitlines()
    if arith is not None:
        if arith["kind"] == "compare":
            # The row is a difference A - B that the specification tests for equality: what is missing is
            # which of the three cases holds, not the inequality the row happens to print as.
            out.append('  need compare' if search_limited else
                       f"  need compare (the prover did not settle the comparison from {arith['total_facts']} inequalities in context)")
            rel_facts = set(arith.get("relevant_facts") or ())
            gvars = []
            for g in arith["goals"]:
                m = re.match(r"^(.*?) (>=|<=) (.*)$", g)
                a, b = (m.group(1), m.group(3)) if m else (g, "0")
                a_raw = re.sub(r"\s*\([^)]*\)$", "", a.strip())
                nonneg = (b == "0") and (
                    f"{a_raw} >= 0" in rel_facts
                    or f"0 <= {a_raw}" in rel_facts
                    or any(
                        (fm := re.match(rf"^{re.escape(a_raw)}\s*>=\s*(\d+)$", rf)) is not None and int(fm.group(1)) >= 0
                        for rf in rel_facts
                    )
                )
                if search_limited:
                    out.append(f"  comparison at this step: {a} versus {b}")
                elif nonneg:
                    out.append(f"  cannot decide: is {a} equal to 0 or above it? (already >= 0; the proof needs one of the two to follow from the facts)")
                else:
                    out.append(f"  cannot decide: is {a} equal to {b}, below it, or above it? (the proof needs one of the three to follow from the facts)")
                gvars.extend(re.findall(r"\(([A-Za-z_]\w*)\)", g))
                for tok in re.findall(r"\b([A-Za-z_]\w*)\b", g):
                    if not re.fullmatch(r"(?:v\d+|r\d+[a-z]*|x\d+|w\d+|rax|rbx|rcx|rdx|rsi|rdi|rbp|rsp)", tok):
                        gvars.append(tok)
            spec_hits = _matching_spec_comparisons(
                spec_text, arith.get("raw_goals"), contract, goal_vars=gvars
            )
            if spec_hits:
                out.append("  possible spec comparison(s) (heuristic text match):")
                for sh in spec_hits:
                    out.append(f"    {sh}")
        else:
            out.append(f"  need {arith['kind']}" if search_limited else
                       f"  need {arith['kind']} (arithmetic fact not shown from {arith['total_facts']} inequalities in context)")
            for g in arith["goals"]:
                out.append(f"  goal at this step: {g}" if search_limited else f"  cannot show: {g}")
            if arith["kind"] == "below":
                gvars = []
                for g in arith["goals"]:
                    gvars.extend(re.findall(r"\(([A-Za-z_]\w*)\)", g))
                    for tok in re.findall(r"\b([A-Za-z_]\w*)\b", g):
                        if not re.fullmatch(r"(?:v\d+|r\d+[a-z]*|x\d+|w\d+|rax|rbx|rcx|rdx|rsi|rdi|rbp|rsp)", tok):
                            gvars.append(tok)
                spec_hits = _matching_spec_comparisons(
                    spec_text, arith.get("raw_goals"), contract, goal_vars=gvars
                )
                if spec_hits:
                    out.append("  possible spec condition(s) (heuristic text match):")
                    for sh in spec_hits:
                        out.append(f"    {sh}")
        if arith.get("var_origins"):
            out.append("  where:")
            for vo in arith["var_origins"]:
                out.append(f"    {vo}")
        if arith["relevant_facts"]:
            out.append("  relevant facts:")
            for f in arith["relevant_facts"]:
                out.append(f"    {f}")
    else:
        spec_need = parse_spec_need(reason)
        if spec_need is not None:
            out.append(f"  {spec_need['header']}")
            if spec_need["goal"]:
                out.append(f"  specification goal to show: {spec_need['goal']}")
            if spec_need["calls_by_fn"]:
                parts = []
                for fn_nm, (n_open, n_res) in spec_need["calls_by_fn"].items():
                    bits = []
                    if n_open:
                        bits.append(f"{n_open} open")
                    if n_res:
                        bits.append(f"{n_res} resolved")
                    parts.append(f"`{fn_nm}` ({', '.join(bits)})")
                out.append("  specification calls in context: " + ", ".join(parts))
        elif raw_lines and raw_lines[0].strip() == "need held":
            n_held = next((l.split()[1] for l in raw_lines[1:] if l.startswith("c ") and len(l.split()) >= 2), "?")
            calls = _held_calls(reason, target, info, contract)
            if calls:
                out.append(f"  need held: {calls['needed']}")
                out.extend(f"    held {i}: {call}" for i, call in enumerate(calls['held']))
                if not calls['held']:
                    out.append("    no call values held")
            else:
                out.append(f"  need held: no match found among {n_held} held value(s)")
        else:
            for line in raw_lines:
                out.append(f"  {line}")
    hint = _diagnostic_hint(reason, target, info, contract, row, arith=arith,
                            contracts=_contracts_map(spec_text) if spec_text else None,
                            obligation=obligation)
    out.extend(_place_lines(_place_context(info, row)))
    if hint and not (search_limited and (arith or {}).get('kind') == 'compare'):
        out.append(f"  {hint}")
    return _demangle_module_names("\n".join(out), info), arith


def format_also_proof_failures(also_failures, target="x86-64", spec_text=None, max_chars=2200):
    """Compact summary of other functions in the same `.ode` file that also fail proof when checked
    modularly against callees' declared contracts. Groups identical hard refusals across helpers,
    preserves the last (entry) function when it failed, and stays within `max_chars`."""
    if not also_failures:
        return ""
    contracts_map = _contracts_map(spec_text) if spec_text else None
    entries = []
    for item in also_failures:
        fn_sym = item.get("fn_sym") or "?"
        pc = item.get("pc")
        reason = item.get("reason") or ""
        info = item.get("info")
        contract = item.get("contract")
        # Secondary probing runs with a small fast-fail budget; never misreport non-hard
        # fast-fail budget stops on already-imported `use` module functions as failures in this file.
        if re.match(r"^m\d+__", fn_sym) and not reason.lstrip().startswith("refused:"):
            continue
        row = None
        if info is not None and pc is not None:
            row = next((r for r in info["line_map"] if r["pc"] == pc), None)
            if row is None:
                before = [r for r in info["line_map"] if r["pc"] <= pc]
                row = before[-1] if before else None
        loc = ""
        src_line = ""
        if row is not None:
            rel = os.path.relpath(row["file"], ROOT) if row["file"].startswith(ROOT) else row["file"]
            loc = f"{rel}:{row['line']}"
            src_line = (row.get("hl_src") or row.get("typed") or "").strip()
        elif pc is not None:
            loc = f"pc +0x{pc:x}"
        arith = parse_arithmetic_need(reason, target, info, contract)
        if arith is not None:
            if arith["kind"] == "compare":
                g0 = arith["goals"][0] if arith["goals"] else ""
                m = re.match(r"^(.*?) (>=|<=) (.*)$", g0)
                a, b = (m.group(1), m.group(3)) if m else (g0, "0")
                short_why = f"need compare: cannot decide whether {a} == {b}, <, or >"
            else:
                g0 = arith["goals"][0] if arith["goals"] else ""
                short_why = f"need {arith['kind']}: cannot show {g0}" if g0 else f"need {arith['kind']}"
            group_key = None
        else:
            sn = parse_spec_need(reason)
            if sn is not None:
                short_why = sn["header"] + (f" ({sn['goal']})" if sn["goal"] else "")
                group_key = None
            else:
                first_ln = (reason.strip().splitlines() or ["refused"])[0].strip()
                short_why = first_ln
                group_key = first_ln if first_ln.startswith("refused:") else None
        hint = _diagnostic_hint(reason, target, info, contract, row, arith=arith, contracts=contracts_map) or ""
        entries.append({
            "fn_sym": _demangle_module_names(fn_sym, info), "loc": loc, "src": src_line,
            "why": _demangle_module_names(short_why, info), "hint": _demangle_module_names(hint, info),
            "group_key": group_key,
        })
    if not entries:
        return ""

    rendered = []
    seen_groups = {}
    for idx, e in enumerate(entries):
        gk = e["group_key"]
        is_last = (idx == len(entries) - 1)
        if gk is not None and not is_last and gk in seen_groups:
            seen_groups[gk]["dups"].append((e["fn_sym"], e["loc"]))
            continue
        blk = {"entry": e, "dups": [], "is_last": is_last}
        rendered.append(blk)
        if gk is not None and not is_last:
            seen_groups[gk] = blk

    def _fmt_block(blk, include_hint=True):
        e = blk["entry"]
        hdr = f"  - fn `{e['fn_sym']}`" + (f" ({e['loc']})" if e["loc"] else "")
        if e["src"]:
            hdr += f": `{e['src'][:90]}`"
        lines = [hdr, f"    {e['why']}"]
        if blk["dups"]:
            dup_s = ", ".join(f"`{nm}` ({lc})" if lc else f"`{nm}`" for nm, lc in blk["dups"][:10])
            if len(blk["dups"]) > 10:
                dup_s += f", ... (+{len(blk['dups']) - 10} more)"
            lines.append(f"    same refusal also in: {dup_s}")
        if include_hint and e["hint"]:
            lines.append(f"    {e['hint']}")
        return "\n".join(lines)

    header = "also, other functions in this file also fail proof (checked against callees' contracts):"
    out_blocks = []
    used = len(header) + 1
    last_blk = rendered[-1] if len(rendered) > 1 else None
    last_txt = _fmt_block(last_blk, include_hint=True) if last_blk else ""
    reserve = (len(last_txt) + 1) if last_blk else 0
    body_blks = rendered[:-1] if last_blk else rendered
    skipped = []
    for blk in body_blks:
        txt = _fmt_block(blk, include_hint=True)
        if used + len(txt) + 1 + reserve > max_chars:
            txt_short = _fmt_block(blk, include_hint=False)
            if used + len(txt_short) + 1 + reserve <= max_chars:
                out_blocks.append(txt_short)
                used += len(txt_short) + 1
            else:
                skipped.append(blk["entry"]["fn_sym"])
        else:
            out_blocks.append(txt)
            used += len(txt) + 1
    if skipped:
        out_blocks.append("  - ... also failing: " + ", ".join(f"`{nm}`" for nm in skipped))
    if last_blk is not None:
        if used + len(last_txt) + 1 <= max_chars + 200:
            out_blocks.append(last_txt)
        else:
            out_blocks.append(_fmt_block(last_blk, include_hint=False))
    return header + "\n" + "\n".join(out_blocks)


def default_args_from_spec(spec_text, symbol, target, align=0):
    """Derive clean non-overlapping buffer addresses and sample lengths from a function's contract."""
    import ode as kspec_ode
    spec = kspec_ode.Spec(spec_text)
    if symbol not in spec.contracts:
        return {}, {}
    arg_regs = ARG_REGS_ARM if target == "arm64" else ARG_REGS_X86
    init_regs = {}
    init_mem = {}
    c = spec.contracts[symbol]
    # Distinct pages + distinct low-12-bit offsets (+0x400 per arg) so default aligned buffers have no artificial 4K aliasing.
    base = 0x100000
    step = 0x10400
    params = _cget(c, "args") or []
    for idx, (pname, ptype) in enumerate(params):
        if idx >= len(arg_regs):
            break
        reg = arg_regs[idx]
        t = str(ptype).strip()
        if t in ("number", "u64", "u32", "byte", "any"):
            init_regs[reg] = 64
        else:
            addr = base + idx * step + align
            init_regs[reg] = addr
            for k in range(256):
                init_mem[addr + k] = (k * 17 + 1) & 0xFF
    return init_regs, init_mem


def parse_arg_overrides(items):
    out = {}
    for item in items or ():
        if "=" not in item:
            raise SystemExit(f"ode_tool: --arg expects REG=VALUE, not {item!r}")
        k, v = item.split("=", 1)
        out[k.strip()] = int(v.strip(), 0)
    return out


def parse_budgets(args):
    out = {}
    for key in ("max_bytes", "max_icache_lines", "max_frame_bytes", "max_loop_cycles",
                "max_line_splits", "max_page_crossings", "max_stlf_partial", "max_alias_4k"):
        val = getattr(args, key, None)
        if val is not None:
            out[key] = val
    return out


def _contracts_map(spec_text):
    try:
        import ode as kspec_ode
        return kspec_ode.Spec(spec_text).contracts
    except Exception:
        return {}


def run_check(src_path, fn_names=None, arch=None,
              do_trace=False, align=0, arg_overrides=None, budgets=None, target=None, stores=()):
    """Compile -> prove -> verify via `odeverify` -> optional performance & memory advice.
    Returns a structured dict with verdict (`shown`, `refused`, `no proof found`, or `FALSE`),
    timings, diagnostics mapped to source lines, decoded arithmetic goals, and advice."""
    import built, estimate, odec, ode_unified, prove, refute_conc, statement
    t0 = time.time()
    src_text = odec.read_source(src_path)
    parsed = ode_unified.parse_unified(src_text, src_path, stores=stores, target=target)
    resolved_target, compiled = compile_source(src_path, fn_names, target=target, stores=stores, parsed=parsed)
    t_compile = time.time() - t0
    by_sym = {info["symbol"]: info for info in compiled}

    spec_text, _ = ode_unified.extract_spec(parsed, target_key=target or resolved_target, include_calling=True, src=src_path)
    target = resolved_target
    contracts = _contracts_map(spec_text)

    # Per-function compiler inputs are not libraries. Only pack publishes objects.
    with tempfile.TemporaryDirectory() as work_dir:
        targets = []
        progs, lmaps = {}, {}
        for info in compiled:
            sym = info["symbol"]
            obj_path = os.path.join(work_dir, f"{sym}.o")
            with open(obj_path, "wb") as f:
                f.write(info["elf"])
            pl_text = info["places"].get(sym, "")
            targets.append((obj_path, sym, pl_text))
            _, dec = estimate.decode_object(obj_path, sym, target)
            progs[sym] = dec
            lmaps[sym] = info["line_map"]

        st_path = os.path.join(work_dir, "out.statement")
        pf_path = os.path.join(work_dir, "out.proof")

        # Ensure Lean binaries are built
        built.built("odeverify")
        verify_exe = prove.EXE
        t1 = time.time()
        try:
            numbers = prove.prove(spec_text, targets, st_path, pf_path)
            t_prove = time.time() - t1
        except SystemExit as exc:
            t_prove = time.time() - t1
            if prove.is_fact_cap_msg(str(exc)):
                m_pc = re.search(r"(?m)^at \+(\d+)\b", str(exc))
                m_fn = re.search(r"(?m)^in (\S+)\b", str(exc))
                pc = int(m_pc.group(1)) if m_pc else None
                fn_sym = m_fn.group(1) if m_fn else None
                loc_msg = str(exc)
            else:
                pc, fn_sym, loc_msg = prove.locate(st_path, pf_path)
            raw = loc_msg or str(exc)
            if fn_sym is None:
                m = re.search(r"in (\S+)", str(exc))
                if m: fn_sym = m.group(1)
            if fn_sym is None:
                m = re.search(r"no proof of (\S+) found", str(exc))
                if m: fn_sym = m.group(1)
            if pc is None:
                m = re.search(r"at \+(\d+)", str(exc))
                if m: pc = int(m.group(1))
            diag, arith = format_source_diagnostic(
                by_sym, pc, fn_sym, raw, target=target, contract=contracts.get(fn_sym), spec_text=spec_text,
                search_limited='search budget exceeded' in str(exc),
            )
            ref = None
            probe_sym = fn_sym if fn_sym in progs else compiled[-1]["symbol"]
            if probe_sym in progs:
                ref = refute_conc.refute_function(progs, probe_sym, spec_text, target)
                diag = diag + "\n" + refute_conc.format_refutation(ref, probe_sym)
            verdict = "FALSE" if (ref and ref["status"] == "FALSE") else "no proof found"
            return {
                "verdict": verdict,
                "target": target,
                "compile_s": round(t_compile, 3),
                "prove_s": round(t_prove, 3),
                "verify_s": 0.0,
                "pc": pc,
                "fn": fn_sym,
                "arithmetic": arith,
                "refutation": ref,
                "diagnostic": diag,
                "raw": str(exc),
            }

        # Run the independent Lean verifier binary `odeverify` directly as the final arbiter
        t2 = time.time()
        tab = statement.table_for(st_path)
        vr = subprocess.run([verify_exe, tab, st_path, pf_path], capture_output=True, text=True)
        t_verify = time.time() - t2
        if vr.returncode != 0 or not vr.stdout.startswith("shown"):
            pc, fn_sym, loc_msg = prove.locate(st_path, pf_path)
            diag, arith = format_source_diagnostic(
                by_sym, pc, fn_sym, loc_msg or vr.stdout, target=target, contract=contracts.get(fn_sym), spec_text=spec_text,
            )
            probe_sym = fn_sym if fn_sym in progs else compiled[-1]["symbol"]
            ref = refute_conc.refute_function(progs, probe_sym, spec_text, target) if probe_sym in progs else None
            if ref is not None:
                diag = diag + "\n" + refute_conc.format_refutation(ref, probe_sym)
            verdict = "FALSE" if (ref and ref["status"] == "FALSE") else "refused"
            return {
                "verdict": verdict,
                "target": target,
                "compile_s": round(t_compile, 3),
                "prove_s": round(t_prove, 3),
                "verify_s": round(t_verify, 3),
                "pc": pc,
                "fn": fn_sym,
                "arithmetic": arith,
                "refutation": ref,
                "diagnostic": diag,
                "raw": vr.stdout,
            }

        # Collect static + optional memory advice for the top/last compiled function
        top = compiled[-1]
        top_sym = top["symbol"]
        static_rep = estimate.static_analyze(progs[top_sym], target, arch, lmaps[top_sym], top["frame"])
        mem_rep = None
        if do_trace or arg_overrides:
            init_r, init_m = default_args_from_spec(spec_text, top_sym, target, align=align)
            if arg_overrides:
                init_r.update(arg_overrides)
            tr = estimate.trace_memory(progs, top_sym, target, init_regs=init_r, init_mem=init_m, line_maps=lmaps)
            mem_rep = estimate.analyze_memory(tr, target, arch, top["frame"])
        eff_budgets = dict(top.get("budget") or {})
        if budgets:
            eff_budgets.update(budgets)
        budget_errs = estimate.check_budgets(static_rep, mem_rep, eff_budgets)

        return {
            "verdict": "shown",
            "target": target,
            "functions": [info["symbol"] for info in compiled],
            "code_bytes": {info["symbol"]: info["code_bytes"] for info in compiled},
            "proof_bytes": os.path.getsize(pf_path),
            "proof_runs": numbers,
            "compile_s": round(t_compile, 3),
            "prove_s": round(t_prove, 3),
            "verify_s": round(t_verify, 3),
            "top_symbol": top_sym,
            "static": static_rep,
            "memory": mem_rep,
            "budgets": eff_budgets,
            "budget_errors": budget_errs,
            "advice_text": estimate.format_report(top_sym, static_rep, mem_rep),
        }


def run_advise(src_path, fn_name=None, *, target=None, show_asm=False, line=None,
               expect_contract=None, **source_options):
    """Route CLI and worker requests through the same library reader."""
    binary = os.fspath(src_path).endswith(".o")
    if not binary and os.path.isfile(src_path):
        with open(src_path, "rb") as f:
            binary = f.read(4) == b"\x7fELF"
    if binary:
        if any(source_options.values()):
            raise ValueError("a library takes no source or simulation options")
        import ode_proof_view
        return ode_proof_view.inspect(src_path, line=line, fn=fn_name, target=target,
                                      expect=expect_contract, asm=show_asm)
    if line is not None or expect_contract is not None:
        raise ValueError("--line and --expect-contract require a proof-carrying object")
    return _source_advice(src_path, fn_name, target=target, show_asm=show_asm, **source_options)


def _source_advice(src_path, fn_name=None, arch=None, do_trace=False, align=0,
                   arg_overrides=None, budgets=None, target=None, all_archs=False,
                   show_asm=False, show_lanes=False, stores=()):
    """Compile and run static + optional memory/SIMD-lane advice without invoking Lean."""
    import estimate, ode_hl, ode_unified, refute_conc
    target, compiled = compile_source(src_path, None, target=target, stores=stores)
    by_name = {info["name"]: info for info in compiled}
    by_sym = {info["symbol"]: info for info in compiled}
    if fn_name is None:
        top = compiled[-1]
    elif fn_name in by_name:
        top = by_name[fn_name]
    elif fn_name in by_sym:
        top = by_sym[fn_name]
    else:
        raise SystemExit(f"ode_tool: {src_path}: no function {fn_name}")
    top_sym = top["symbol"]
    asm_text = None
    raw_src = None
    if show_asm or show_lanes or do_trace or arg_overrides:
        with open(src_path, "r", encoding="utf-8") as f:
            raw_src = f.read()
    parsed_u = ode_unified.parse_unified(raw_src, src_path, stores=stores, target=target) if raw_src is not None else None
    if show_asm and parsed_u is not None:
        fn_rec = parsed_u["fns_by_name"].get(top["name"])
        if fn_rec is not None:
            im = ode_unified._select_impl(fn_rec, target, src_path)
            if im is not None and im.get("hl_meta") is not None:
                asm_text = ode_hl.format_asm_report(top["name"], im["hl_meta"], top.get("line_map"))
        if asm_text is None:
            rows = [f"    +0x{r['pc']:03x} ({r['len']:2d}B)  {r['asm']}" for r in top.get("line_map", [])]
            asm_text = f"emitted assembly ({top['name']}, {target}):\n" + "\n".join(rows)
    spec_text = None
    if (show_lanes or do_trace or arg_overrides) and parsed_u is not None:
        spec_text, _ = ode_unified.extract_spec(parsed_u, target_key=target, fn_name=top["name"], include_calling=True, src=src_path)
    with tempfile.TemporaryDirectory() as td:
        progs, lmaps = {}, {}
        for info in compiled:
            sym = info["symbol"]
            op = os.path.join(td, f"{sym}.o")
            with open(op, "wb") as f:
                f.write(info["elf"])
            _, dec = estimate.decode_object(op, sym, target)
            progs[sym] = dec
            lmaps[sym] = info["line_map"]
        static_rep = estimate.static_analyze(
            progs[top_sym], target, arch, lmaps[top_sym], top["frame"], all_archs=all_archs
        )
        mem_rep = None
        if do_trace or arg_overrides:
            init_r, init_m = default_args_from_spec(spec_text, top_sym, target, align=align) if spec_text else ({}, {})
            if arg_overrides:
                init_r.update(arg_overrides)
            tr = estimate.trace_memory(progs, top_sym, target, init_regs=init_r, init_mem=init_m, line_maps=lmaps)
            mem_rep = estimate.analyze_memory(tr, target, arch, top["frame"])
        lanes_text = None
        if show_lanes and spec_text:
            ref_res = refute_conc.refute_function(progs, top_sym, spec_text, target, line_maps=lmaps)
            trace = refute_conc.lane_trace(progs, top_sym, spec_text, target, lmaps, numbers=ref_res.get("numbers"))
            if trace == []:
                trace = [f"SIMD lane trace ({top_sym}, {target}): no instruction leaves a word of an argument in a vector register"]
            lanes_text = "\n".join((trace or []) + [refute_conc.format_refutation(ref_res, top_sym)])
        eff_budgets = dict(top.get("budget") or {})
        if budgets:
            eff_budgets.update(budgets)
        budget_errs = estimate.check_budgets(static_rep, mem_rep, eff_budgets)
        advice = estimate.format_report(top_sym, static_rep, mem_rep)
        if asm_text:
            advice = asm_text + "\n\n" + advice
        if lanes_text:
            advice = advice + "\n\n" + lanes_text
        return {
            "target": target,
            "symbol": top_sym,
            "static": static_rep,
            "memory": mem_rep,
            "budgets": eff_budgets,
            "budget_errors": budget_errs,
            "asm_text": asm_text,
            "lanes_text": lanes_text,
            "advice_text": advice,
        }


def run_refute(src_path, fn_names=None, cases=16, seed=1, target=None, stores=()):
    """Compile and run table-driven concrete counterexample probes (no Lean needed)."""
    import estimate, odec, ode_unified, refute_conc
    src_text = odec.read_source(src_path)
    parsed = ode_unified.parse_unified(src_text, src_path, stores=stores, target=target)
    resolved_target, compiled = compile_source(src_path, fn_names, target=target, stores=stores, parsed=parsed)
    spec_text, _ = ode_unified.extract_spec(parsed, target_key=target or resolved_target, include_calling=True, src=src_path)
    with tempfile.TemporaryDirectory() as td:
        progs = {}
        for info in compiled:
            sym = info["symbol"]
            op = os.path.join(td, f"{sym}.o")
            with open(op, "wb") as f:
                f.write(info["elf"])
            _, dec = estimate.decode_object(op, sym, resolved_target)
            progs[sym] = dec
        results = {}
        for info in compiled:
            if fn_names and info['name'] not in fn_names:
                continue
            sym = info["symbol"]
            results[sym] = refute_conc.refute_function(progs, sym, spec_text, resolved_target, cases=cases, seed=seed)
        return resolved_target, results


def _profile(name):
    # Only commands that use advice need the processor profiles installed.
    import estimate
    if name not in estimate.ARCHS:
        raise argparse.ArgumentTypeError(f"invalid choice: {name!r} (choose from {', '.join(sorted(estimate.ARCHS))})")
    return name


def _add_common_flags(p):
    p.add_argument("--store", "-S", action="append", default=[], help="directory to search for content-addressed `use` modules (repeatable)")
    p.add_argument("--json", action="store_true", help="emit machine-readable JSON output")
    p.add_argument("--arch", type=_profile, default=None, help="microarchitecture profile")
    p.add_argument("--all-archs", action="store_true", help="print static pipeline estimates across all calibrated CPUs for this target")
    p.add_argument("--trace", action="store_true", help="run concrete memory-access trace via core/conc.py")
    p.add_argument("--align", type=int, default=0, help="byte misalignment added to default buffer addresses")
    p.add_argument("--arg", action="append", default=[], help="initial register value REG=VAL (repeatable)")
    p.add_argument("--max-bytes", type=int, default=None)
    p.add_argument("--max-icache-lines", type=int, default=None)
    p.add_argument("--max-frame-bytes", type=int, default=None)
    p.add_argument("--max-loop-cycles", type=int, default=None)
    p.add_argument("--max-line-splits", type=int, default=None)
    p.add_argument("--max-page-crossings", type=int, default=None)
    p.add_argument("--max-stlf-partial", type=int, default=None)
    p.add_argument("--max-alias-4k", type=int, default=None)


def _json_safe(obj):
    if isinstance(obj, (str, int, float, bool)) or obj is None:
        return obj
    if isinstance(obj, bytes):
        return obj.hex()
    if isinstance(obj, dict):
        return {str(k): _json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_json_safe(x) for x in obj]
    return str(obj)


def handle_request(req):
    """Handle one JSON-lines request for `ode_tool.py serve`; returns a JSON-safe response dict."""
    cmd = req.get("cmd")
    try:
        if "proof" in req:
            raise ValueError("a proof must come from the library's .ode.proof section")
        if cmd == "check":
            if req.get("out") is not None:
                raise ValueError("check does not write objects; use pack")
            res = run_check(req["source"], fn_names=req.get("fn"),
                            arch=req.get("arch"), do_trace=bool(req.get("trace", False)),
                            align=int(req.get("align", 0)), arg_overrides=req.get("args") or None,
                            budgets=req.get("budgets") or None, target=req.get("target"),
                            stores=req.get("store") or ())
            return {"ok": res["verdict"] == "shown" and not res.get("budget_errors"), "result": _json_safe(res)}
        if cmd == "advise":
            res = run_advise(req["source"], fn_name=req.get("fn"), target=req.get("target"),
                             line=req.get("line"), expect_contract=req.get("expect_contract"),
                             show_asm=bool(req.get("asm")), show_lanes=bool(req.get("lanes")),
                             arch=req.get("arch"), do_trace=bool(req.get("trace")),
                             align=int(req.get("align", 0)), arg_overrides=req.get("args"),
                             budgets=req.get("budgets"), stores=req.get("store") or ())
            ok = res["verdict"] == "shown" if "verdict" in res else not res["budget_errors"]
            return {"ok": ok, "result": _json_safe(res)}
        if cmd == "refute":
            target, res = run_refute(req["source"], fn_names=req.get("fn"),
                                     cases=int(req.get("cases", 16)), seed=int(req.get("seed", 1)),
                                     target=req.get("target"), stores=req.get("store") or ())
            any_false = any(v["status"] == "FALSE" for v in res.values())
            return {"ok": not any_false, "target": target, "results": _json_safe(res)}
        return {"ok": False, "error": f"unknown cmd: {cmd!r}"}
    except BaseException as exc:
        if isinstance(exc, KeyboardInterrupt):
            raise
        err = str(exc)
        out = {"ok": False, "error": err}
        hint = _compile_error_hint(err)
        if hint:
            out["hint"] = hint
        return out


def _norm_target(target, style="pack"):
    """Normalize target architecture spelling (`x86-64`/`x86_64`/`amd64`, `arm64`/`aarch64`)."""
    if target is None:
        return None
    t = target.strip().lower()
    if t in ("x86-64", "x86_64", "amd64", "x64"):
        return "x86-64" if style == "exec" else "x86_64"
    if t in ("arm64", "aarch64"):
        return "arm64"
    raise ValueError(f"unsupported target `{target}` (expected `x86-64` or `arm64`)")


def _parse_alias_path(items, flag_name):
    out = []
    for item in items or ():
        if "=" not in item:
            raise ValueError(f"{flag_name} expects ALIAS=PATH.o, got `{item}`")
        alias, path = item.split("=", 1)
        alias, path = alias.strip(), path.strip()
        if not alias or not path:
            raise ValueError(f"{flag_name} expects ALIAS=PATH.o, got `{item}`")
        if not os.path.isfile(path):
            raise FileNotFoundError(f"library object not found for `{alias}`: {path}")
        out.append((alias, path))
    return out


def _run_build_exec(args):
    import ode_audit, ode_canon, ode_exec, ode_exec_prove

    tgt = _norm_target(args.target or "x86-64", style="exec")
    arch = _norm_target(tgt, style="pack")
    if not args.prove_start_only and not args.out:
        raise ValueError("build-exec requires --out BINARY (or --prove-start-only DIR)")
    ex_dir = os.path.join(ROOT, "examples", "b3stdin")
    std_stores = [os.path.join(ROOT, "std")] + list(args.store or ())
    bob_hex_src = os.path.join(ex_dir, "bob_hex.ode")

    if args.preset == "b3stdin-stream":
        carol_path = args.contract or os.path.join(
            ex_dir,
            "carol_b3stdin_stream_arm64.ocl" if tgt == "arm64" else "carol_b3stdin_stream_x86_64.ocl",
        )
        alice_src = os.path.join(
            ex_dir,
            "alice_blake3_stream_alt.ode" if args.impl == "alt" else "alice_blake3_stream.ode",
        )
        fn_specs = [
            (fn, (fn + "_v2") if args.impl == "alt" else fn)
            for fn in ode_exec_prove.STREAM_B3_SYMS
        ]
        want_ensures = "hex64_nl(bytes_of(b3_hash(stdin)))"
        out_sexpr = "(call hex64_nl (call bytes_of (call b3_hash (name stdin))))"
    elif args.preset == "b3stdin-1k":
        carol_path = args.contract or os.path.join(
            ex_dir,
            "carol_b3stdin_arm64.ocl" if tgt == "arm64" else "carol_b3stdin_x86_64.ocl",
        )
        alice_src = os.path.join(
            ex_dir,
            "alice_blake3_alt.ode" if args.impl == "alt" else "alice_blake3.ode",
        )
        fn_specs = [
            ("blake3_one_chunk", "blake3_one_chunk_v2" if args.impl == "alt" else "blake3_one_chunk"),
        ]
        want_ensures = "hex64_nl(bytes_of(b3_one_chunk(stdin)))"
        out_sexpr = "(call hex64_nl (call bytes_of (call b3_one_chunk (name stdin))))"
    else:
        raise ValueError(f"unsupported preset `{args.preset}`")

    if not os.path.isfile(carol_path):
        raise FileNotFoundError(f"contract file not found: {carol_path}")
    with open(carol_path, "rb") as f:
        carol_bytes = f.read()
    spec_stack, spec_max_stdin, got_ensures = ode_exec.parse_exec_contract_params(carol_bytes)
    if got_ensures != want_ensures:
        raise ValueError(
            f"contract `{carol_path}` ensures `{got_ensures}`, incompatible with preset `{args.preset}` (`{want_ensures}`)"
        )

    # Phase 1: Prove `_start` from canonical `.ocl` contracts before packing any library `.o`.
    ocl_pairs = []
    for alias, src_fn in fn_specs:
        cinfo = ode_canon.canonicalize_file(alice_src, contract_name=src_fn, target=arch, stores=std_stores)
        ocl_pairs.append((alias, cinfo["canonical"]))
    c_hex = ode_canon.canonicalize_file(bob_hex_src, contract_name="hex64_nl", target=arch, stores=std_stores)
    ocl_pairs.append(("hex64_nl", c_hex["canonical"]))

    callees = ode_exec_prove.parse_callee_contracts_from_ocl(tgt, ocl_pairs, carol_bytes)
    defs = ode_exec_prove.parse_defs_from_ocl(carol_bytes, ocl_pairs)
    if args.preset == "b3stdin-stream":
        start_o, places, dirs = ode_exec_prove.build_b3stdin_stream_start(tgt)
    else:
        start_o, places = ode_exec_prove.build_b3stdin_start(tgt, "blake3_one_chunk", "hex64_nl")
        dirs = None
    start_proof = ode_exec_prove.prove_start_elf(
        start_o, tgt, spec_stack, spec_max_stdin, out_sexpr, callees, places,
        defs=defs, directives_by_pc=dirs,
    )

    if args.prove_start_only:
        os.makedirs(args.prove_start_only, exist_ok=True)
        so_path = os.path.join(args.prove_start_only, "_start.o")
        sp_path = os.path.join(args.prove_start_only, "_start.proof")
        with open(so_path, "wb") as f:
            f.write(start_o)
        with open(sp_path, "w", encoding="utf-8") as f:
            f.write(start_proof)
        res = {
            "verdict": "proved_start",
            "preset": args.preset,
            "target": tgt,
            "contract": os.path.abspath(carol_path),
            "start_object": os.path.abspath(so_path),
            "start_proof": os.path.abspath(sp_path),
            "callee_contracts": {
                alias: ode_canon.blake3_b32(ocl.encode("utf-8"))
                for alias, ocl in ocl_pairs
            },
        }
        if args.json:
            print(json.dumps(_json_safe(res), indent=2, sort_keys=True))
        else:
            print(f"PROVED _start ({args.preset}, target {tgt}) without library objects:")
            print(f"  START OBJECT: {res['start_object']}")
            print(f"  START PROOF:  {res['start_proof']}")
            print(f"  CONTRACT:     {res['contract']}")
            for alias, cid in res["callee_contracts"].items():
                print(f"  CALLEE {alias:22s} {cid}")
        return 0

    # Phase 2: Pack library `.o` objects (reusing any `--lib-override ALIAS=PATH.o` without re-proving).
    overrides = dict(_parse_alias_path(args.lib_override, "--lib-override"))
    lib_objs = []
    with tempfile.TemporaryDirectory(prefix="ode_build_exec_") as td:
        out_lib_dir = args.save_libs or td
        os.makedirs(out_lib_dir, exist_ok=True)
        for alias, src_fn in fn_specs + [("hex64_nl", "hex64_nl")]:
            if alias in overrides:
                with open(overrides[alias], "rb") as f:
                    ob = f.read()
                if args.save_libs:
                    dst = os.path.join(out_lib_dir, f"{alias}.o")
                    if os.path.abspath(overrides[alias]) != os.path.abspath(dst):
                        with open(dst, "wb") as df:
                            df.write(ob)
            else:
                src_p = bob_hex_src if alias == "hex64_nl" else alice_src
                obj_p = os.path.join(out_lib_dir, f"{alias}.o")
                pr = ode_audit.pack_verified(
                    src_p, obj_p, fn_name=src_fn, target=arch,
                    c_abi=True, stores=std_stores, verifier=args.verifier,
                )
                if pr["verdict"] != "shown":
                    raise RuntimeError(f"packing library `{alias}` ({src_fn}) failed: {pr}")
                with open(obj_p, "rb") as f:
                    ob = f.read()
            lib_objs.append((alias, ob))

    _, ares = ode_exec.link_executable(
        lib_objs, start_o, start_proof, carol_bytes, tgt,
        out_path=args.out, verifier=args.verifier,
    )
    if args.json:
        print(json.dumps(_json_safe(ares), indent=2, sort_keys=True))
    else:
        print(ode_audit.format_audit_report(ares))
    return 0 if ares["verdict"] == "shown" else 1


def _run_link_exec(args):
    import ode_audit, ode_exec

    if not os.path.isfile(args.start):
        raise FileNotFoundError(f"`_start` object not found: {args.start}")
    if not os.path.isfile(args.start_proof):
        raise FileNotFoundError(f"`_start` proof not found: {args.start_proof}")
    if not os.path.isfile(args.contract):
        raise FileNotFoundError(f"contract file not found: {args.contract}")
    with open(args.start, "rb") as f:
        start_o = f.read()
    with open(args.start_proof, "r", encoding="utf-8") as f:
        start_proof = f.read()
    with open(args.contract, "rb") as f:
        carol_bytes = f.read()
    if args.target:
        tgt = _norm_target(args.target, style="exec")
    else:
        tgt = ode_audit.parse_elf64(start_o)["target"]
    lib_objs = []
    for alias, path in _parse_alias_path(args.lib, "--lib"):
        with open(path, "rb") as f:
            lib_objs.append((alias, f.read()))
    _, ares = ode_exec.link_executable(
        lib_objs, start_o, start_proof, carol_bytes, tgt,
        out_path=args.out, verifier=args.verifier,
    )
    if args.json:
        print(json.dumps(_json_safe(ares), indent=2, sort_keys=True))
    else:
        print(ode_audit.format_audit_report(ares))
    return 0 if ares["verdict"] == "shown" else 1


def main(argv=None):
    ap = argparse.ArgumentParser(prog="ode_tool.py", description="Integrated Ode 2.0 compiler, prover, verifier runner, and advisor.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_chk = sub.add_parser("check", help="compile, prove, verify via odeverify, and print advice")
    p_chk.add_argument("source", help="Ode 2.0 .ode source file")
    p_chk.add_argument("--fn", action="append", default=None, help="function name(s) in source (default: all)")
    p_chk.add_argument("--target", default=None, help="target architecture (e.g. x86_64, arm64) for multi-target .ode")
    _add_common_flags(p_chk)

    p_adv = sub.add_parser("advise", help="inspect code from source or a proof from a binary")
    p_adv.add_argument("source", help="Ode 2.0 source or a proof-carrying library")
    p_adv.add_argument("--expect-contract", help="contract ID to require for a library")
    p_adv.add_argument("--line", type=int, help="explain the proof group containing this line (from 1)")
    p_adv.add_argument("--fn", default=None, help="function name (default: last in source) or proof symbol (default: all)")
    p_adv.add_argument("--target", default=None, help="target architecture (e.g. x86_64, arm64) for multi-target .ode")
    p_adv.add_argument("--asm", action="store_true", help="print register allocation and assembly, or a library’s decoded instructions")
    p_adv.add_argument("--lanes", action="store_true", help="say where each 32-bit word of the arguments goes through the vector registers, and look for a counterexample")
    _add_common_flags(p_adv)

    p_cmp = sub.add_parser("compare", help="compare two Ode 2.0 variants side by side (with optional verification)")
    p_cmp.add_argument("source_a", help="first .ode variant (A)")
    p_cmp.add_argument("source_b", help="second .ode variant (B)")
    p_cmp.add_argument("--fn", default=None, help="function name or symbol to compare")
    p_cmp.add_argument("--target", default=None, help="target architecture (x86_64, arm64)")
    p_cmp.add_argument("--verify", action="store_true", help="verify both variants via odeverify")
    _add_common_flags(p_cmp)

    p_ref = sub.add_parser("refute", help="run concrete counterexample probes via core/conc.py (no Lean)")
    p_ref.add_argument("source", help="Ode 2.0 .ode source file")
    p_ref.add_argument("--target", default=None, help="target architecture (x86_64, arm64)")
    p_ref.add_argument("--store", "-S", action="append", default=[], help="directory to search for content-addressed `use` modules (repeatable)")
    p_ref.add_argument("--json", action="store_true", help="emit machine-readable JSON output")
    p_ref.add_argument("--fn", action="append", default=None, help="function name(s) in source (default: all)")
    p_ref.add_argument("--cases", type=int, default=16, help="number of concrete probe cases per function")
    p_ref.add_argument("--seed", type=int, default=1)

    sub.add_parser("serve", help="persistent JSON-lines worker on stdin/stdout (keeps tables and Python warm)")

    p_hsh = sub.add_parser("hash", help="print the 52-char lowercase base-32 BLAKE3-256 module digest of .ode file(s)")
    p_hsh.add_argument("files", nargs="+", help=".ode module file(s) to hash")

    p_can = sub.add_parser("canon", help="extract/canonicalize a contract to nameless .ocl and print its 52-char BLAKE3 ID")
    p_can.add_argument("spec", help="Ode 2.0 .ode source file or .ocl contract file")
    p_can.add_argument("--contract", "--fn", dest="contract", default=None, help="function/contract name (required if file defines multiple)")
    p_can.add_argument("--target", default=None, help="target architecture (x86_64, arm64) for multi-target .ode")
    p_can.add_argument("--store", "-S", action="append", default=[], help="directory to search for content-addressed `use` modules (repeatable)")
    p_can.add_argument("--out-dir", default=None, help="write hash-named <52-char-b32>.ocl file into this directory")
    p_can.add_argument("--glossary-out", default=None, help="write author-name glossary JSON to this path")
    p_can.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_pck = sub.add_parser("pack", help="compile .ode, bind symbol to ode_<52-char-b32>, embed .ode.ocl and .ode.proof, and audit")
    p_pck.add_argument("source", help="Ode 2.0 .ode source file")
    p_pck.add_argument("--out", required=True, help="output ELF .o with its contract and proof")
    p_pck.add_argument("--fn", default=None, help="function name in source (default: last in source)")
    p_pck.add_argument("--target", default=None, help="target architecture (x86_64, arm64) for multi-target .ode")
    p_pck.add_argument("--store", "-S", action="append", default=[], help="directory to search for content-addressed `use` modules (repeatable)")
    p_pck.add_argument("--c-abi", action="store_true", help="export the packed entry function with the C ABI for C/Rust FFI callers")
    p_pck.add_argument("--glossary-out", default=None, help="write separate author glossary JSON")
    p_pck.add_argument("--verifier", choices=("odeverify", "verify2", "both"), default="odeverify", help="verifier(s) used to audit the packed binary (default: odeverify; use `both` for dual verification)")
    p_pck.add_argument("--show-search", action="store_true", help="report proof discovery and trimming; with --json include every query")
    p_pck.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_aud = sub.add_parser("audit", help="check coverage, .ode.ocl, BLAKE3 hashes and .ode.proof (object or static ELF64 executable)")
    p_aud.add_argument("binary", help="compiled ELF64 object (.o) or static Linux executable to audit")
    p_aud.add_argument("--expect-contract", default=None, help="full 52-char lowercase base-32 BLAKE3 contract ID")
    p_aud.add_argument("--contract", default=None, help="external canonical .ocl contract file (must match embedded .ode.ocl byte-for-byte)")
    p_aud.add_argument("--glossary", default=None, help="optional local glossary JSON for --show-contract rendering")
    p_aud.add_argument("--show-contract", action="store_true", help="print the verified canonical contract")
    p_aud.add_argument("--verifier", choices=("odeverify", "verify2", "both"), default="odeverify", help="proof verifier(s) to run: odeverify (Lean 4), verify2 (standalone Rust ode-verify2), or both")
    p_aud.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_bex = sub.add_parser("build-exec", help="build and verify a standalone proof-carrying static Linux ELF64 executable")
    p_bex.add_argument("--preset", choices=("b3stdin-stream", "b3stdin-1k"), default="b3stdin-stream", help="executable preset to build (default: b3stdin-stream, arbitrary length up to 2^64-1 B)")
    p_bex.add_argument("--impl", choices=("primary", "alt"), default="primary", help="Alice library implementation: primary or independent swappable alt")
    p_bex.add_argument("--target", default="x86-64", help="target Linux architecture: x86-64 or arm64 (default: x86-64)")
    p_bex.add_argument("--contract", default=None, help="Carol's canonical executable .ocl contract (default: preset contract for target)")
    p_bex.add_argument("--out", default=None, help="output standalone static Linux ELF64 executable path")
    p_bex.add_argument("--prove-start-only", metavar="DIR", default=None, help="prove `_start` from `.ocl` contracts alone before Alice delivers `.o` files; write `_start.o` and `_start.proof` to DIR")
    p_bex.add_argument("--save-libs", metavar="DIR", default=None, help="also write packed proof-carrying library `.o` files into DIR for `link-exec` reuse")
    p_bex.add_argument("--lib-override", action="append", default=[], metavar="ALIAS=PATH.o", help="swap in a pre-packed library `.o` for ALIAS without re-proving (repeatable)")
    p_bex.add_argument("--store", "-S", action="append", default=[], help="extra module store directory (repeatable)")
    p_bex.add_argument("--verifier", choices=("odeverify", "verify2", "both"), default="both", help="verifier(s) used to audit the executable (default: both)")
    p_bex.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_lex = sub.add_parser("link-exec", help="link pre-proved `_start` and proof-carrying `.o` libraries into a static Linux ELF64 executable without re-proving")
    p_lex.add_argument("--start", required=True, help="assembled `_start` ELF64 object (.o)")
    p_lex.add_argument("--start-proof", required=True, help="Bob's pre-proved `for _start` proof file")
    p_lex.add_argument("--lib", action="append", default=[], metavar="ALIAS=PATH.o", help="verified proof-carrying library object bound to ALIAS (repeatable)")
    p_lex.add_argument("--contract", required=True, help="Carol's canonical executable `.ocl` contract file")
    p_lex.add_argument("--target", default=None, help="target architecture (auto-detected from --start if omitted)")
    p_lex.add_argument("--out", required=True, help="output standalone static Linux ELF64 executable path")
    p_lex.add_argument("--verifier", choices=("odeverify", "verify2", "both"), default="both", help="verifier(s) used to audit the linked executable (default: both)")
    p_lex.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_st = sub.add_parser("spec-test", help="evaluate a `spec fn` in an Ode 2.0 .ode or .ocl file on concrete JSON inputs")
    p_st.add_argument("spec", help="Ode 2.0 .ode or .ocl file")
    p_st.add_argument("--call", required=True, help="definition name (canonical e.g. f0, or glossary name with --glossary)")
    p_st.add_argument("--arg", action="append", default=[], help="JSON-encoded argument (repeat for each parameter)")
    p_st.add_argument("--store", "-S", action="append", default=[], help="directory to search for content-addressed `use` modules (repeatable)")
    p_st.add_argument("--glossary", default=None, help="optional glossary JSON mapping canonical names to human names")

    args = ap.parse_args(argv)
    if args.cmd == "serve":
        for line in sys.stdin:
            line = line.strip()
            if not line:
                continue
            try:
                req = json.loads(line)
            except json.JSONDecodeError as exc:
                resp = {"ok": False, "error": f"bad json: {exc}"}
            else:
                resp = handle_request(req)
            sys.stdout.write(json.dumps(resp) + "\n")
            sys.stdout.flush()
        return 0

    overrides = parse_arg_overrides(getattr(args, "arg", None)) if args.cmd in ("check", "advise", "compare") else {}
    budgets = parse_budgets(args) if args.cmd in ("check", "advise", "compare") else {}

    if hasattr(args, "target") and args.target is not None and args.cmd in ("check", "advise", "compare", "refute", "canon", "pack"):
        args.target = _norm_target(args.target, style="pack")

    if args.cmd == "build-exec":
        return _run_build_exec(args)

    if args.cmd == "link-exec":
        return _run_link_exec(args)

    if args.cmd == "hash":
        import ode_unified
        for fp in args.files:
            print(f"{ode_unified.module_hash_file(fp)}  {fp}")
        return 0

    if args.cmd == "check":
        res = run_check(args.source, fn_names=args.fn, arch=args.arch,
                        do_trace=args.trace, align=args.align, arg_overrides=overrides,
                        budgets=budgets, target=args.target, stores=args.store)
        if args.json:
            print(json.dumps(_json_safe(res)))
            if res["verdict"] != "shown": return 1
            return 2 if res["budget_errors"] else 0
        if res["verdict"] != "shown":
            print(res["diagnostic"])
            return 1
        syms = ", ".join(res["functions"])
        print(f"shown: {syms} (target {res['target']}, proof {res['proof_bytes']} B; "
              f"compile {res['compile_s']:.2f}s, prove {res['prove_s']:.2f}s, verify {res['verify_s']:.2f}s)")
        print(res["advice_text"])
        if res["budget_errors"]:
            for e in res["budget_errors"]:
                print("FAIL:", e)
            return 2
        return 0

    if args.cmd == "advise":
        res = run_advise(args.source, fn_name=args.fn, arch=args.arch, do_trace=args.trace,
                         align=args.align, arg_overrides=overrides, budgets=budgets, target=args.target,
                         all_archs=args.all_archs, show_asm=args.asm, show_lanes=args.lanes, stores=args.store,
                         line=args.line, expect_contract=args.expect_contract)
        if "verdict" in res:
            import ode_proof_view
            print(json.dumps(res) if args.json else ode_proof_view.render(res))
            return 0 if res["verdict"] == "shown" else 1
        if args.json:
            print(json.dumps(_json_safe(res)))
            return 2 if res["budget_errors"] else 0
        print(res["advice_text"])
        if res["budget_errors"]:
            for e in res["budget_errors"]:
                print("FAIL:", e)
            return 2
        return 0

    if args.cmd == "compare":
        import estimate
        if args.verify:
            ra = run_check(args.source_a, fn_names=[args.fn] if args.fn else None, arch=args.arch,
                           do_trace=args.trace, align=args.align, arg_overrides=overrides, target=args.target, stores=args.store)
            rb = run_check(args.source_b, fn_names=[args.fn] if args.fn else None, arch=args.arch,
                           do_trace=args.trace, align=args.align, arg_overrides=overrides, target=args.target, stores=args.store)
            if args.json:
                print(json.dumps(_json_safe({"a": ra, "b": rb})))
                return 0 if (ra["verdict"] == "shown" and rb["verdict"] == "shown") else 1
            print(f"verdicts: A={ra['verdict']}, B={rb['verdict']}")
            if ra["verdict"] != "shown": print("A:\n" + ra["diagnostic"])
            if rb["verdict"] != "shown": print("B:\n" + rb["diagnostic"])
            if ra["verdict"] != "shown" or rb["verdict"] != "shown":
                return 1
            print(estimate.compare_reports(os.path.basename(args.source_a), ra["static"], ra["memory"],
                                           os.path.basename(args.source_b), rb["static"], rb["memory"]))
            return 0
        ra = _source_advice(args.source_a, fn_name=args.fn, arch=args.arch, do_trace=args.trace,
                            align=args.align, arg_overrides=overrides, target=args.target, stores=args.store)
        rb = _source_advice(args.source_b, fn_name=args.fn, arch=args.arch, do_trace=args.trace,
                            align=args.align, arg_overrides=overrides, target=args.target, stores=args.store)
        if args.json:
            print(json.dumps(_json_safe({"a": ra, "b": rb})))
            return 0
        print(estimate.compare_reports(os.path.basename(args.source_a), ra["static"], ra["memory"],
                                       os.path.basename(args.source_b), rb["static"], rb["memory"]))
        return 0

    if args.cmd == "refute":
        import refute_conc
        target, results = run_refute(args.source, fn_names=args.fn, cases=args.cases,
                                     seed=args.seed, target=args.target, stores=args.store)
        any_false = any(res["status"] == "FALSE" for res in results.values())
        if args.json:
            print(json.dumps(_json_safe({"target": target, "results": results})))
            return 1 if any_false else 0
        for sym, res in results.items():
            print(refute_conc.format_refutation(res, sym))
        return 1 if any_false else 0

    if args.cmd == "canon":
        import ode_canon
        res = ode_canon.canonicalize_file(args.spec, contract_name=args.contract, target=args.target, stores=args.store)
        out_path = None
        if args.out_dir:
            os.makedirs(args.out_dir, exist_ok=True)
            out_path = os.path.join(args.out_dir, ode_canon.ocl_filename(res["contract_id"]))
            with open(out_path, "w", encoding="utf-8") as of:
                of.write(res["canonical"])
        if args.glossary_out:
            with open(args.glossary_out, "w", encoding="utf-8") as gf:
                json.dump({"contract_id": res["contract_id"], "glossary": res["glossary"]}, gf, indent=2, sort_keys=True)
                gf.write("\n")
        if args.json:
            payload = dict(res)
            if out_path is not None:
                payload["ocl_path"] = out_path
            print(json.dumps(payload, indent=2, sort_keys=True))
            return 0
        print(f"BLAKE3(contract): {res['contract_id']}")
        print(f"SYMBOL:           {res['symbol']}")
        if out_path is not None:
            print(f"WROTE:            {out_path}")
        print("")
        print(res["canonical"].rstrip())
        return 0

    if args.cmd == "pack":
        import ode_audit
        search = {} if args.show_search else None
        try:
            res = ode_audit.pack_verified(
                args.source, args.out,
                fn_name=args.fn, target=args.target, glossary_out=args.glossary_out,
                c_abi=args.c_abi, stores=args.store, verifier=args.verifier, search=search,
            )
        except ode_audit.PackProofError as exc:
            by_sym = {exc.fn_sym: exc.info} if (exc.fn_sym and exc.info) else {}
            search_limited = 'search budget exceeded' in str(exc)
            diag, arith = format_source_diagnostic(
                by_sym, exc.pc, exc.fn_sym, exc.reason,
                target=exc.target, contract=exc.contract, spec_text=exc.spec_text,
                search_limited=search_limited,
            )
            also_txt = format_also_proof_failures(
                exc.also_failures, target=exc.target, spec_text=exc.spec_text,
            )
            report = '\n'.join(s for s in (diag, exc.extra_note, also_txt) if s)
            counterexample = exc.reason.startswith('refused with a proof:')
            if args.json:
                reason, site = _parse_obligation_meta(exc.reason)
                if arith and arith['kind'] in ('compare', 'below'):
                    # A comparison is a question, not a demand for one particular inequality.
                    labels = _var_labels(exc.target, exc.info, exc.contract)
                    arith['goals'] = [_fmt_lin_expr(row, labels) + ' versus 0' for row in arith['raw_goals']]
                selected = dict(function=exc.fn_sym, pc=exc.pc, site=site, search_limited=search_limited,
                                request=reason.partition('\n')[0], arithmetic=arith,
                                spec=parse_spec_need(reason))
                calls = _held_calls(reason, exc.target, exc.info, exc.contract)
                if calls:
                    selected['calls'] = calls
                row = next((r for r in (exc.info or {}).get('line_map', ()) if r['pc'] == exc.pc), None)
                place = _place_context(exc.info, row)
                if place:
                    selected['place'] = place
                result = {} if search is None else dict(search=search)
                result.update(diagnostic=report, selected=selected,
                              verdict='refused with a proof' if counterexample else 'no proof found')
                print(json.dumps(result))
                return 1
            if search is not None:
                print(format_search(search, exc.fn_sym))
                if not counterexample:
                    print('Selected diagnostic (not necessarily the final probe):')
            print(report)
            return 1
        except Exception as exc:
            # variables without a register, and declarations that give every one of them one: what comes after them
            ahead = after_the_declarations(args, str(exc))
            if ahead is None:
                raise
            raise type(exc)(str(exc) + "\n" + ahead) from exc
        except SystemExit as exc:
            msg = str(exc)
            marker = "The verifier's last word:\n"
            body = msg.split(marker, 1)[1] if marker in msg else msg
            if body.lstrip().startswith("need "):
                tgt = args.target or "x86_64"
                diag, _ = format_source_diagnostic({}, None, None, body, target=tgt)
                print(diag)
                return 1
            raise
        if search is not None:
            res['search'] = search
            if not args.json:
                print(format_search(search))
        if args.json:
            print(json.dumps(_json_safe(res), indent=2, sort_keys=True))
            return 0 if res["verdict"] == "shown" else 1
        print(ode_audit.format_audit_report(res))
        return 0 if res["verdict"] == "shown" else 1

    if args.cmd == "audit":
        import ode_audit, struct
        if args.glossary and not args.show_contract:
            raise ValueError("--glossary requires --show-contract")
        is_et_exec = False
        if os.path.isfile(args.binary):
            with open(args.binary, "rb") as _bf:
                _hdr = _bf.read(18)
            is_et_exec = (
                len(_hdr) >= 18
                and _hdr[:4] == b"\x7fELF"
                and _hdr[4] == 2
                and _hdr[5] == 1
                and struct.unpack_from("<H", _hdr, 16)[0] == 2
            )
        if is_et_exec:
            import ode_exec
            res = ode_exec.audit_executable(
                args.binary,
                expect_ocl_path=args.contract,
                expect_contract_id=args.expect_contract,
                verifier=args.verifier,
                review_contract=args.show_contract,
            )
        else:
            res = ode_audit.audit_binary(
                args.binary,
                expect_contract=args.expect_contract,
                contract_path=args.contract,
                verifier=args.verifier,
                review_contract=args.show_contract,
            )
        glossary = None
        if args.glossary:
            with open(args.glossary, "r", encoding="utf-8") as gf:
                gdata = json.load(gf)
            glossary = gdata.get("glossary", gdata)
        if args.json:
            print(json.dumps(_json_safe(res), indent=2, sort_keys=True))
            return 0 if res["verdict"] == "shown" else 1
        print(ode_audit.format_audit_report(res, show_contract=args.show_contract, glossary=glossary))
        return 0 if res["verdict"] == "shown" else 1

    if args.cmd == "spec-test":
        import ode_audit
        val = ode_audit.run_spec_test(args.spec, args.call, args.arg, glossary_path=args.glossary, stores=args.store)
        print(json.dumps(val))
        return 0


def _cli():
    """`main`, with what the source or the command line got wrong said in one line (exit 2), no traceback.
    Any other exception is a fault of the tool and keeps its traceback."""
    try:
        return main()
    except SystemExit as exc:
        if isinstance(exc.code, str) and exc.code:
            print(exc.code, file=sys.stderr)
            hint = _compile_error_hint(exc.code)
            if hint:
                print(f"  {hint}", file=sys.stderr)
            return 2
        raise
    except Exception as exc:
        if isinstance(exc, (ValueError, FileNotFoundError)) or type(exc).__name__ in ("UnifiedErr", "Err"):
            print(f"ode: {exc}", file=sys.stderr)
            hint = _compile_error_hint(str(exc))
            if hint:
                print(f"  {hint}", file=sys.stderr)
            return 2
        raise


if __name__ == "__main__":
    sys.exit(_cli())
