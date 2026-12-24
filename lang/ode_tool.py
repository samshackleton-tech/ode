#!/usr/bin/env python3
"""ode_tool: compiler, prover, verifier runner, and performance/memory advisor for Ode.
Works on both x86-64 and AArch64. The audit front end binds the object and
contract to a statement and extracts the embedded evidence. Lean odeverify
and/or Rust ode-verify2 decide the verdict on those records.

Subcommands (run `ode <cmd> --help` or `python3 lang/ode_tool.py <cmd> --help` for full options):
    check      Compile, prove, and verify an `.ode` file (`--target`, `--fn`, `--store`).
    pack       Compile, prove, and emit a proof-carrying `.o` (`--out`, `--target`, `--c-abi`, `--verifier`).
    build-exec Build and dual-verify a standalone static Linux ELF64 executable (`--preset`, `--target`, `--out`).
    build-runner  Prove the entry and its local functions from the two orders.
    link       Put an object and those it requires into one object, and verify that (`--out`).
    link-exec  Verify and link the runner and library archives without re-proving.
    audit      Independently verify a library `.o` or static ELF64 executable without source (`--contract`, `--verifier`).
    advise     Inspect lowering and performance, or inspect an object and its embedded proof (`--line`).
    compare    Compare pipeline estimates across two `.ode` implementations.
    canon      Print canonical Accord `.acc` contract text and 52-char BLAKE3 contract ID.
    hash       Print the 52-char BLAKE3 source digest of an `.ode` module (for `use alias = "..."`).
    refute     Search for concrete counterexamples to a failing contract obligation.
    spec-test  Execute a contract specification on concrete JSON arguments.
"""
import argparse, errno, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "advice"), os.path.join(ROOT, "proof-core"),
          os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "arm64"), os.path.join(ROOT, "core")):
    if d not in sys.path:
        sys.path.insert(0, d)

ARG_REGS_X86 = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
ARG_REGS_ARM = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
# Exact variable numbering matching proof-core/Machine.lean (note AArch64: sp is 4, x4 is 31, and 18 has no name).
REG_NAMES_X86 = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
                 "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
REG_NAMES_ARM = ["x0", "x1", "x2", "x3", "sp", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15",
                 "x16", "x17", "", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29", "x30", "x4"]
CALLEE_SAVED_X86 = {"rbx", "rbp", "r12", "r13", "r14", "r15"}
CALLEE_SAVED_ARM = {f"x{i}" for i in range(19, 31)}
M64 = 1 << 64


def _source_module(src_path, fn_names, target, stores, as_helper):
    """Use the same call boundary for assembly, probes and proofs."""
    import odec, ode_unified
    if as_helper and not fn_names:
        raise ValueError('--as-helper requires --fn')
    src_text = odec.read_source(src_path)
    parsed = ode_unified.parse_unified(src_text, src_path, stores=stores, target=target,
                                       helper_names=fn_names if as_helper else ())
    if as_helper:
        for name in fn_names:
            if parsed['fns_by_name'].get(name, {}).get('extern_c'):
                raise ValueError(f'`{name}` is an external C entry, not a private helper')
    return parsed


def compile_source(src_path, fn_names=None, target=None, stores=(), parsed=None):
    """Compile the requested functions and the local callees needed to run them."""
    import odec, ode_unified, ode_audit
    if parsed is None:
        parsed = ode_unified.parse_unified(odec.read_source(src_path), src_path, stores=stores, target=target)
    names = {fn['symbol']: fn['name'] for fn in parsed['fns'] if fn['symbol'] not in parsed['contracts']}
    want = list(fn_names) if fn_names else list(names.values())
    requested = len(want)
    if not want:
        raise ValueError(f"{src_path}: source contains no `fn` definitions")
    # Infer calling conventions over the module. Demand machine code only
    # for the selection and its actual call edges, not other drafts.
    use_target = target or ode_unified.target_source_view(parsed, None, src_path, want)[0]
    compiled = []
    for name in want:
        inf = odec.compile_info(src_path, name, target=use_target, stores=stores, parsed=parsed)
        compiled.append(inf)
        if fn_names:
            for sym in ode_audit._called_symbols(inf['elf']):
                if sym in names and names[sym] not in want:
                    want.append(names[sym])
    # The last requested function remains the focus for advice. The statement
    # builder orders dependencies for proof independently of selection order.
    return use_target.split(':', 1)[0], compiled[requested:] + compiled[:requested]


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


def _entry_names(target, contract):
    """The first variables are register values at entry, not later local aliases."""
    calling = _cget(contract, 'calling') or {}
    if calling.get('in'):
        return {reg: name for name, reg in calling['in'].items()}
    regs = ARG_REGS_ARM if target == 'arm64' else ARG_REGS_X86
    return {reg: arg[0] for reg, arg in zip(regs, _cget(contract, 'args') or ())}


def _var_labels(target, contract):
    names = _entry_names(target, contract)
    regs = REG_NAMES_ARM if target == 'arm64' else REG_NAMES_X86
    return [f'{r}({names[r]})' if r in names and names[r] != r else r for r in regs] + ['rodata']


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
        elif l == 0 and h == M64 - 1:
            tags[idx] = f"v{idx} (u64 0..2^64-1)"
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


def _row_parts(nums, labels):
    """Put positive and negative terms on opposite sides, retaining the direction."""
    c = nums[0] if nums else 0
    pos, neg = [], []
    for i, a in enumerate(nums[1:]):
        if a:
            name = labels[i] if i < len(labels) else f"v{i}"
            term = name if abs(a) == 1 else f"{abs(a)}*{name}"
            (pos if a > 0 else neg).append(term)
    if not pos and not neg:
        return _fmt_const(c), '>=', '0'
    if not pos:
        return ' + '.join(neg), '<=', _fmt_const(c)
    if not neg:
        return ' + '.join(pos), '>=', _fmt_const(-c)
    if c:
        (pos if c > 0 else neg).append(_fmt_const(abs(c)))
    return ' + '.join(pos), '>=', ' + '.join(neg)


def format_inequality(nums, labels):
    """Format a verifier row meaning c + sum a_i*v_i >= 0."""
    return ' '.join(_row_parts(nums, labels))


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


def _format_var_origins(vo_lines, labels, info=None, bounds=None):
    """Render origins with source names when available, or just rows for an object."""
    out = []
    seen = set()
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
        elif kind in ("div", "mod", "rotr"):
            op_sym = {"div": "/", "mod": "%", "rotr": ">>>"}[kind]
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
        elif kind == 'call':
            desc = _call_rows(rest, labels, info)
        elif kind == "word32":
            desc = f"u32 word term #{rest.strip()}"
        if desc is not None:
            seen.add(vidx)
            name = (bounds or {}).get(vidx, f'v{vidx}') if kind == 'call' else f'v{vidx}'
            out.append(f"{name} = {desc}")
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
    if not facts and not goals and kind != 'branch':
        return None
    labels = _var_labels(target, contract)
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
    goals = goals[:4]
    if kind == 'below':
        fmt_goals = []
        for row in goals:
            left, op, right = _row_parts(row, goal_labels)
            strict = '<' if op == '>=' else '>'
            fmt_goals.append(f'{left} {strict} {right} or {left} {op} {right}?')
    elif kind == 'compare':
        fmt_goals = [_fmt_lin_expr(row, labels) + ' versus 0' for row in goals]
    elif kind == 'samebyte':
        # The first row in each pair is a variable number, not an inequality.
        fmt_goals = [f'v{v[0]} if {_fmt_lin_expr(d, labels)} == 0' for v, d in zip(goals[::2], goals[1::2])]
    elif kind == 'branch_neq':
        fmt_goals = [_fmt_lin_expr(row, labels) + ' != 0' for row in goals]
    else:
        fmt_goals = [format_inequality(g, goal_labels) for g in goals]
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
    origins = _format_var_origins(vo_lines, labels, info, anon_tags)
    data = {
        "kind": kind, "goals": fmt_goals, "raw_goals": goals,
        "relevant_facts": rel_facts, "total_facts": len(facts),
        "var_origins": origins,
    }
    if kind == 'compare':
        # A matching row can rule out an endpoint. Only use facts with
        # exactly the same coefficients, not a guess from a displayed name.
        data['comparisons'] = []
        for row in goals:
            a, op, b = _row_parts(row, goal_labels)
            opposite = [-n for n in row]
            left, right = (row, opposite) if op == '>=' else (opposite, row)
            ge, le = [any(f[0] <= g[0] and f[1:] == g[1:] for f in facts) for g in (left, right)]
            choices = ['=='] + ([] if ge else ['<']) + ([] if le else ['>'])
            data['comparisons'].append(dict(left=a, right=b, cases=choices))
    return data


# These requests ask the producer to choose a proof step. Only entail and
# same ask it to establish the displayed inequalities as obligations.
_PROOF_CHOICES = {
    'know': 'candidate facts the prover may supply, not a list of requirements',
    'branch': 'follow the path or prove it impossible',
    'branch_neq': 'keep the inequality or consider the two possible signs of the difference',
    'shift': 'prove this bound for an exact shift or use the low bits',
    'samebyte': 'reuse a byte at an equal offset or record a new byte',
}


def _call_terms(text, target, info, contract):
    """Label symbolic rows with entry values, not later register owners."""
    return _call_rows(text, _var_labels(target, contract), info)


def _call_rows(text, labels, info):
    def argument(m):
        nums = _parse_sparse_row_tokens(m[1].split())
        return _fmt_lin_expr(nums, labels) if nums is not None else m[0]

    return _demangle_module_names(re.sub(r'\[([-0-9: ]+)\]', argument, text), info)


def _held_calls(reason, target, info, contract):
    """Render the diagnostic replay, not a guess based on the source expression."""
    if not reason.startswith('need held\n'):
        return None
    def render(s):
        return _call_terms(s, target, info, contract)
    lines = reason.splitlines()
    needed = next((render(s[7:]) for s in lines if s.startswith('wanted ')), None)
    if needed is None:
        return None
    held = [render(s.split(' ', 2)[2]) for s in lines if re.match(r'^held \d+ ', s)]
    return {'needed': needed, 'held': held}


def _boundary(info, row, group, pc=None):
    """Look up a specific copy of a proof place, even in a repeated block."""
    if pc is not None and pc != (row or {}).get('pc'):
        row = next((r for r in info.get('line_map', ()) if r['pc'] == pc), None)
    i = (row or {}).get('lowered_index')
    if i is None:
        return None
    records = (info.get('hl_meta') or {}).get(group, ())
    return next((rec for rec in records if rec.get('instruction') == i), None)


def _place_context(info, row, obligation=None):
    """The named boundary, or the lexical context of an instruction."""
    meta = (info or {}).get('hl_meta') or {}
    phase = (obligation or {}).get('phase', '')
    if info and phase.startswith(('join-', 'loop-')):
        group = 'joins' if phase.startswith('join-') else 'loops'
        rec = _boundary(info, row, group, obligation.get('pc'))
        if not rec:
            return None
    else:
        site = meta.get('place_at', {}).get((row or {}).get('lowered_index'))
        if not site:
            return None
        group, idx = site
        rec = meta[group][idx]
    return dict(kind=rec.get('kind', 'join'), line=rec['line'],
                facts=[(kind, _demangle_module_names(text, info)) for kind, text in rec['place_facts']],
                writes=[_demangle_module_names(w, info) for w in rec.get('writes', ())],
                decreases=_demangle_module_names(rec.get('decreases'), info))


def _place_lines(place):
    if not place:
        return []
    lines = [f"  lexical context: lowered clauses at {place['kind']} line {place['line']}:"]
    grouped = {}
    for origin, clause in place['facts']:
        label = {'maintains': 'invariant', 'type_bound': 'type', 'for_bound': 'loop bound'}.get(origin, origin)
        grouped.setdefault(label, []).append(clause)
    if place['writes']:
        grouped['output'] = place['writes']
    if place['decreases']:
        grouped['decreases'] = [place['decreases']]
    for label, clauses in grouped.items():
        preview = ', '.join(clauses[:3])
        if len(preview) > 200:
            preview = preview[:197] + '...'
        extra = f' (+{len(clauses)-3} more)' if len(clauses) > 3 else ''
        lines.append(f'    {label}: {preview}{extra}')
    return lines if grouped else lines + ['    no explicit facts or output prefix']


def parse_spec_need(reason, target='x86_64', info=None, contract=None):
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
    equation = next((l[9:] for l in raw_lines if l.startswith('equation ')), None)
    if equation:
        goal_desc = f"`{_call_terms(equation, target, info, contract)}`"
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
        label = name if name == sym or sym.startswith('accord_') else f'{name} ({sym})'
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


def _input_detail(line, row, contracts):
    """Use the failing ABI position from replay, not a guess from the source line."""
    m = re.fullmatch(r'input (\d+) (.+)', line)
    if not m:
        return line
    i = int(m[1])
    callee = _called((row or {}).get('asm'), tail=True)
    args = _cget(contracts.get(callee), 'args') or ()
    label = f"argument {i + 1}"
    if i < len(args):
        label += f" (`{args[i][0]}`)"
    if callee:
        label += f" of `{callee}`"
    return f"{label}: {m[2]}"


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
        f"For individual bytes or offsets not divisible by four, use `{nm}: [N]u8` or `{nm}: []u8`."
    )


def _unwritten_list_hint(info, contract, row):
    """A byte-list postcondition needs evidence for all output bytes."""
    leaves = _cget(contract, "leaves") or []
    runs = list(dict.fromkeys(lv.get("name") for lv in leaves if isinstance(lv, dict) and lv.get("name")))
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


def _frame_read_notes(info, row, ob, labels):
    """Join the observed load to local spans, without guessing from nearby loops."""
    addr = ob['addr']
    width = int(ob['width'])
    lines = [f"  frame read: {width} byte{'s' if width != 1 else ''} at sp + ({_fmt_lin_expr(addr, labels)})"]
    meta = (info or {}).get('hl_meta') or {}
    src = (row or {}).get('hl_src') or ''
    active = {int(a): (int(n), int(w)) for a, n, w in ob['active']}
    events = {int(a): (int(pc), kind) for a, pc, kind in ob['events']}
    for name, role, loc, _ in meta.get('var_map') or ():
        buf = re.fullmatch(r'buf\[(\d+)\]', str(role))
        slot = re.fullmatch(r'\[sp\+(\d+)\]', str(loc))
        if not buf or not slot:
            continue
        size, off = int(buf[1]), int(slot[1])
        operand = re.search(rf'\b{re.escape(name)}\s*(?:\[[^\]]+\]|\.\w+(?:\([^()]*\))?)', src)
        if len(addr) == 1:
            if not off <= addr[0] < off + size:
                continue
        elif not operand:
            continue
        lines.append(f"  local: `{operand[0] if operand else name}` in {size} bytes at {loc}")
        if off in active:
            n, eb = active[off]
            lines.append(f"  indexed range: {n} bytes, {eb}-byte elements" +
                         ("; load width differs" if eb not in (1, width) else ''))
        elif off in events:
            pc, kind = events[off]
            change = {
                'cells': 'call wrote cells but established no indexed range',
                'indirect': 'call wrote cells but established no indexed range: its list definition is not a direct comprehension',
                'element': 'call wrote cells but established no indexed range: its element is not a definition call',
                'scope': 'join dropped the indexed range: an argument is outside the shared scope',
                'join': 'join dropped a slot overlapping the indexed range',
                'loop': 'loop dropped a slot overlapping the indexed range',
                'instruction': 'instruction removed the indexed range',
            }.get(kind)
            if change:
                source = next((r for r in info['line_map'] if r['pc'] == pc), {})
                site = source.get('line')
                callee = _called(source.get('asm')) if kind in ('cells', 'indirect', 'element') else None
                if kind in ('scope', 'join'):
                    site = (_boundary(info, source, 'joins') or {}).get('line')
                where = (f'`{callee}`, ' if callee else '') + (f'line {site}, ' if site is not None else '')
                lines.append(f"  {change} ({where}pc +0x{pc:x})")
        else:
            lines.append('  no indexed range at this slot')
    return lines


def _return_notes(ob, contract):
    if ob['kind'] == 'field':
        run, offset = ob['run'], int(ob['offset'])
        width, cap = int(ob['width']), int(ob['cap'])
        matches = [name for name, pos, size, bd in _cget(contract, 'out_bounds', ())
                   if (pos, size, bd) == (offset, width, cap)]
        if len(matches) == 1:
            run = matches[0]
        value = f'{run}[{offset}]' if width == 1 else f'{run}.u{width * 8}({offset})'
        lines = [f'  obligation site: output field bound `{value} < {cap}` at function return']
        if 'recorded' in ob:
            lines.append(f"  bound in the current output range: `{value} < {ob['recorded']}`")
        return lines
    if ob['kind'] in ('floor', 'ceiling'):
        lower = ob['kind'] == 'floor'
        bound = _cget(contract, 'ret_from' if lower else 'ret_below')
        label, op = ('lower', '>=') if lower else ('upper', '<')
        detail = f' (`result {op} {bound}`)' if bound is not None else ''
        return [f'  obligation site: {label} bound on the return value{detail}']
    return ['  obligation site: function return (`ensures result == ...`)']



def _diagnostic_hint(reason, target, info=None, contract=None, row=None, arith=None, contracts=None, obligation=None):
    """Produce one concrete, actionable hint tailored to the refusal reason."""
    is_hl = bool(info and info.get("hl_meta"))
    m_need = re.search(r"instruction needs `([^`]+)` of the processor", reason)
    if m_need:
        need_w = m_need.group(1)
        c_needs = _cget(contract, "needs") or []
        if c_needs:
            cur = "`" + ", ".join(f"needs({w})" for w in c_needs) + "`"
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
    if "need entail" in reason:
        asm_s = (row.get("asm", "") if row else "").strip()
        if obligation and obligation.get('phase') == 'returns' and obligation.get('kind') in ('floor', 'ceiling'):
            return None  # The exact bound comes from diagnostic replay, not the shape of a row.
        tail = _called(asm_s, tail=True) if not _called(asm_s) else None
        if tail and _cget(contract, 'returns') is not None and _cget((contracts or {}).get(tail), 'returns') is not None:
            def interval(c):
                return f"{_cget(c, 'ret_from', 0)}..{_cget(c, 'ret_below') or 2**64}"
            return (f"Tail call to `{tail}`: its result range is `{interval(contracts[tail])}`. "
                    f"The caller must establish `{interval(contract)}` from the result and other facts.")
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
                hint = (
                    "hint: exact `-` requires operand >= subtrahend (no underflow); guard before subtracting, "
                    "add the lower bound to `invariant`, or use wrapping `-%` if mod-2^64 wraparound was intended"
                )
                # The recorded range may already have a positive lower bound.
                goals = " ".join(str(g) for g in (arith or {}).get("goals") or [])
                held = next((m.group(2) for m in (re.match(r"\s*(\w+)\b[^=]*=\s*([A-Za-z_][\w.]*\(.*\))\s*$", str(o))
                                                  for o in (arith or {}).get("var_origins") or [])
                             if m and re.search(r"\b%s\b" % re.escape(m.group(1)), goals)), None)
                if held:
                    return (f"Here the operand is held from a call as `{held}`. Exact subtraction needs the lower bound "
                            "above. The result type `u64 in lo..hi` promises `lo <= result < hi`.")
                return hint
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
                "use wrapping `+%`, annotate helper `fn`s with a bounded return (`-> u32`, `-> u8`, or `-> u64 in 0..N`) "
                "so callers know their return range, or guard/bound operands explicitly"
            )
        if is_hl and re.match(r"^lea\b", asm_s):
            return (
                "hint: pointer address could pass buffer end or 2^64 - 1; for a W-byte load (`.u32` = 4 B, `.u64` = 8 B) "
                "at `off + stride * k`, keep `invariant off + max_idx + W <= len` (e.g. `ab + 64 <= rn` for 16 `u32` lanes)"
            )
        if obligation and obligation.get('phase') == 'returns':
            if re.search(r'(?m)^vo \d+ call ', reason):
                return ('A held call gives this proof a value. Its defining equation need not be among the '
                        'arithmetic facts at return.')
            return None
        if obligation and (obligation.get('boundary') or obligation.get('addr')):
            return None  # A range in scope does not explain an arbitrary entailment.
        if is_hl:
            return (
                "hint: how do I know this bound holds here? Check off-by-one guards, add the bound to the loop's `invariant` clause, "
                "or inline a small helper (`inline fn`) if callers need its internal bounds"
            )
        return "hint: check off-by-one bounds, guard before memory access/shift, or strengthen the loop `invariant`"
    if reason.startswith(('need below', 'need compare')) and obligation:
        phase = obligation['phase']
        if phase.startswith(('join-', 'loop-')):
            if obligation.get('kind') == 'assume':
                return ('hint: the proof is building the shared continuation. Check that the earlier '
                        'clauses give the bounds needed to evaluate this one.')
            site = 'a join' if phase.startswith('join-') else 'a loop boundary'
            return (f'hint: the proof can split cases at the return, not at {site}. '
                    'The comparison needs one answer on this path. Explicit comparisons in the code '
                    'can separate the cases. A helper can state the result and its range.')
    if "need below" in reason:
        return ("hint: if both cases are possible, assuming one excludes valid inputs. "
                "A proof case split is not a machine branch.")
    if "need compare" in reason:
        # A register reused by a local does not grant permission to branch.
        regs = REG_NAMES_ARM if target == 'arm64' else REG_NAMES_X86
        names = _entry_names(target, contract)
        trace = _cget(contract, 'trace') or ()
        used = {i for g in (arith or {}).get('raw_goals', ()) for i, x in enumerate(g[1:]) if x}
        if is_hl and used and all(i < len(regs) and names.get(regs[i]) in trace for i in used):
            return ("hint: the comparison row names only inputs marked `vartime`. "
                    "A machine `if ... { ... } else { ... }` still needs a condition the trace may depend on.")
        return ("hint: this is a proof question; never add a machine branch on data kept out of the trace.")
    if re.search(r"reached \d+ specification definition opens", reason):
        site = " at function return" if ((row or {}).get("asm") or "").strip() == "ret" else ""
        return (f"hint: the prover reached its specification unfolding limit{site}. "
                "An intermediate helper can state the result of a named spec call in its `ensures`.")
    if "where the written places begin is not known by a number from where they began before" in reason:
        cursors = re.search(r"prev=([^,)]+),\s*now=([^)]+)", reason)
        if cursors:
            labels = _var_labels(target, contract)
            rows = [_parse_sparse_row_tokens(x.split()) for x in cursors.groups()]
            if all(rows):
                a, b = [_fmt_lin_expr(row, labels) for row in rows]
                return (f"hint: previous cursor `{a}`, current cursor `{b}`. "
                        "The range rule needs their difference to reduce to a constant.")
        return "hint: the range rule needs the new cursor minus the previous one to be a constant."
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
        return (f"`{bname}` is a local stack buffer, not a contract parameter. "
                "A scalar invariant can name its scalar inputs, not this buffer.")
    if m_name:
        nm = m_name.group(1)
        return (
            f"hint: `{nm}` is not in scope in this specification expression — check spelling, "
            f"qualify imported `use` definitions as `alias.{nm}`, and note that local `fn` variables or "
            f"stack arrays cannot be named in contracts unless passed as contract parameters"
        )
    if "neither of the frame nor of a run given" in reason or "a read of the frame where nothing was written" in reason:
        if obligation and obligation.get('kind') == 'read':
            return None  # The frame report already gives the offset, width and range.
        return "the proof has no matching frame value or input range at this address and width."
    if "a write to a run given only to read, or to no run given" in reason:
        return "the store address must identify a writable output or a fixed offset in the local frame."
    if ("bytes that are of no run of words given to read" in reason
            or "bytes written to what is no run given to write" in reason):
        return "vector memory operations need a constant offset into a local array or a fixed-size buffer."
    if "a product of two unknowns: not here yet" in reason:
        return (
            "hint: this refusal came from evaluating a specification expression (`ensures` / `spec fn`) where neither factor of `*` resolved to a constant "
            "(not from runtime code) — write a piecewise `spec fn` with a literal factor in each case (e.g. `if k == 0 { x } else if k == 1 { x * 2 } ...`)"
        )
    if ("a use of a definition can only be said to be equal to a number" in reason
            or "two uses of definitions can only be said to be equal" in reason):
        return ("An invariant can equate a definition call to a value or another call. "
                "An ordering comparison needs numeric operands.")
    if "lt or ge is expected" in reason:
        return (
            "hint: proof-item mismatch — the verifier expected an ordering decision (`lt` or `ge`) at this obligation phase; "
            "check the reported function/site and ensure the ordered comparison or loop/return facts decide the branch"
        )
    if "a called function is given a run of bytes that is not one this function was given, whole" in reason:
        return (
            "hint: this callee requires a whole read-only buffer passed in from the caller's entry contract "
            "(not a sub-slice or local stack buffer filled by stores/`inline fn`); pass the entry buffer whole, "
            "or give the callee a fixed-size parameter (`[N]u8` or a record) and fill the local buffer through a plain contracted `fn` (not `inline fn`)"
        )
    if "a called function is given a run of bytes that is no part of a run of bytes this function was given" in reason:
        if 'slice length and address' in reason and ' bytes:' not in reason:
            return 'hint: a slice needs a range in an entry buffer.'
        return ("hint: a fixed local input needs whole 8-byte cells, known words and separation from the output. "
                "A contracted `fn` can establish an output range; an `inline fn` producer provides only its stores.")
    if "a place says what is written of what is no run given to write" in reason:
        return (
            "hint: `invariant out[0..i] == ...` applies only to a writable contract `out` parameter, not a local stack array; "
            "fill a local array via a byte-ensuring helper call (`ensures out == f(...)`) or `unroll`"
        )
    if "a list is expected" in reason:
        return _unwritten_list_hint(info, contract, row)
    if "bytes of the frame that are not known words" in reason:
        return "the proof has no matching 32-bit words for this vector read. Scalar slots are tracked separately."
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
    if "a number is expected (or a use of a definition whose value is held)" in reason:
        return "This position needs a number or the value of a specification call held here."
    if "the frame does not hold what it held on first coming there" in reason:
        return "A retained frame value must match on every arrival at this place."
    if "bytes at a place of a run that is no number" in reason:
        return (
            "hint: vector loads/stores (`.u32x4`, `.u32x16`) require a constant byte offset divisible by 4/16 "
            "(not a runtime loop index); use scalar `.u64`/`.u32`/`[i]` stores in runtime-offset loops, "
            "or `unroll i in 0..N` so fixed vector offsets fold to constants"
        )
    if re.search(r"bytes that are not (a|two|four|sixteen) words? of the run", reason):
        return _fixed_count_hint(contract, None)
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
            "hint: compare the words used by `bytes_of(...)` with the loads and operations in the code. "
            "The verifier needs terms for the words the result uses, not for every word of the input."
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
    if 'a condition that is not true or false' in reason:
        return ("a specification condition must produce a truth value at this step. "
                "A comparison of two byte sequences is not a scalar comparison.")
    if 'a list made thing by thing: not here yet' in reason:
        return "a comprehension reached the scalar evaluator. Its list of elements is not one numeric value."
    if "a list written out where a number or a use of a definition is expected" in reason:
        return ("hint: a list reached a scalar position. This can occur inside a named definition, "
                "for example when a condition chooses between lists rather than individual elements.")
    if 'list length or width disagrees with the written range' in reason:
        return ('hint: the output check compares element count and element width separately. '
                'Equal byte counts alone do not establish the same layout.')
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
                    f"stores cover offset {off_s} on this path (and note that `mut` runs record aligned wide stores in word mode rather than byte mode)"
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
        return ("The call rule could not bind the arguments in the callee's output equation. "
                "It needs their values at the call, not just a matching result type.")
    if "a byte of what is no run of bytes" in reason:
        return (
            "hint: byte-index syntax `X[i]` expects a byte slice/array, not a list-valued `spec fn` call like `f(...)[i]` — "
            "call a scalar element `spec fn` directly in `invariant`/`ensures`, or pass the whole-list `spec fn` in `invariant out[.. i] == f(...)`"
        )
    if re.search(r"no rule for (?:>>|<<)(?:\s|$)", reason):
        return (
            "hint: in a numeric contract expression use a constant shift count. For example, "
            "`x >> 1` means `x / 2` and `x << 1` means `x * 2`. A word in a specification "
            "has right shift `>>` and right rotation `>>>`, but no left shift."
        )
    if "prover resource limit reached" in reason or "symbolic state grew past" in reason:
        return ('hint: the prover reached its limit on linear facts. Give repeated work a helper contract '
                'or use a loop with an `invariant` for the facts the next iteration needs.')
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


def _parse_path_meta(reason):
    """Strip and parse `path-place`, `path-branch`, `path-neq`, and `path-truncated` lines
    emitted by `odeprove --locate`."""
    if not reason or "path-" not in reason:
        return reason, None
    kept = []
    origin = None
    branches = []
    truncated = 0
    for ln in reason.splitlines():
        s = ln.strip()
        if s.startswith("path-place "):
            parts = s.split()
            if len(parts) == 3 and parts[1].isdigit():
                origin = (int(parts[1]), parts[2])
            continue
        if s.startswith("path-truncated "):
            parts = s.split()
            if len(parts) == 2 and parts[1].isdigit():
                truncated = int(parts[1])
            continue
        if s.startswith("path-branch ") or s.startswith("path-neq "):
            kind = "neq" if s.startswith("path-neq ") else "branch"
            parts = s.split(None, 4)
            if len(parts) >= 4 and parts[1].isdigit() and parts[2].isdigit():
                rows = []
                if len(parts) == 5:
                    for chunk in parts[4].split(";"):
                        r = _parse_sparse_row_tokens(chunk.split())
                        if r is not None:
                            rows.append(r)
                branches.append({
                    "kind": kind,
                    "from_pc": int(parts[1]),
                    "to_pc": int(parts[2]),
                    "dir": parts[3],
                    "rows": rows,
                })
            continue
        kept.append(ln)
    if origin is None and not branches and not truncated:
        return "\n".join(kept), None
    return "\n".join(kept), {"origin": origin, "branches": branches, "truncated": truncated}


def _format_branch_cond(kind, rows, labels):
    if not rows:
        return ""
    if kind == "neq":
        out = []
        for r in rows:
            lhs, _, rhs = _row_parts(r, labels)
            out.append(f"{lhs} != {rhs}")
        return ", ".join(out)
    if len(rows) == 2 and len(rows[0]) == len(rows[1]) and all(a + b == 0 for a, b in zip(rows[0], rows[1])):
        lhs, _, rhs = _row_parts(rows[0], labels)
        return f"{lhs} == {rhs}"
    return ", ".join(format_inequality(r, labels) for r in rows)


def _format_path_notes(path_info, target, info, contract):
    if not path_info:
        return []
    origin = path_info.get("origin")
    branches = path_info.get("branches") or []
    truncated = path_info.get("truncated") or 0
    if origin is None and not branches:
        return []
    labels = _var_labels(target, contract)
    lmap = (info.get("line_map") or []) if info else []

    def _row_for_pc(pc_val):
        hit = next((r for r in lmap if r["pc"] == pc_val), None)
        if hit is not None:
            return hit
        before = [r for r in lmap if r["pc"] <= pc_val]
        return before[-1] if before else None

    out = ["  path to this obligation:"]
    if origin is not None:
        opc, okind = origin
        label = "join" if okind == "join" else "loop head"
        orow = _row_for_pc(opc)
        oline = None
        if okind == "join" and info is not None and orow is not None:
            j = _boundary(info, orow, 'joins', opc)
            if j is not None:
                oline = j["line"]
        if oline is None and orow is not None:
            oline = orow["line"]
        loc = f"line {oline} (+0x{opc:x})" if oline is not None else f"+0x{opc:x}"
        out.append(f"    from {label} at {loc}")
    if truncated:
        out.append(f"    ... ({truncated} earlier branch{'es' if truncated != 1 else ''} omitted)")
    for br in branches:
        brow = _row_for_pc(br["from_pc"])
        loc = f"line {brow['line']} (+0x{br['from_pc']:x} -> +0x{br['to_pc']:x}, {br['dir']})" if brow is not None else f"+0x{br['from_pc']:x} -> +0x{br['to_pc']:x} ({br['dir']})"
        cond = _format_branch_cond(br["kind"], br["rows"], labels)
        src_hint = ""
        if brow is not None:
            snippet = (brow.get("hl_src") or brow.get("typed") or "").strip()
            if snippet:
                if len(snippet) > 64:
                    snippet = snippet[:61] + "..."
                src_hint = f"  `{snippet}`"
        if cond:
            out.append(f"    {loc}: {cond}{src_hint}")
        else:
            out.append(f"    {loc}{src_hint}")
    return out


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
            for key in ('offset', 'width', 'cap', 'recorded'):
                if key in kv:
                    ob[key] = kv[key]
            if phase == 'instruction' and kind == 'read' and ' addr=' in ln:
                ob['addr'] = _parse_sparse_row_tokens(ln.split(' addr=', 1)[1].split())
                for key in ('active', 'events'):
                    ob[key] = [s.split(':') for s in kv[key].split(',') if s]
            if phase == 'instruction' and kind in ('prefix', 'suffix') and ' boundary=' in ln:
                ob['boundary'] = _parse_sparse_row_tokens(ln.split(' boundary=', 1)[1].split())
            if kv.get('unfold'):
                ob['definitions'] = kv['unfold'].split('->')
            continue
        kept.append(ln)
    return "\n".join(kept), ob


def _obligation_site_notes(reason, target, info, row, arith, contract=None, obligation=None):
    """Identify the exact obligation site from `odeprove --locate` metadata (or PC fallback):
    loop entry vs back-edge clause, join merge clause, `ensures` exit, or call site."""
    if obligation and obligation['phase'] == 'returns':
        return _return_notes(obligation, contract)
    if obligation and obligation['phase'] == 'instruction' and obligation.get('addr'):
        return _frame_read_notes(info, row, obligation, _var_labels(target, contract))
    if not info or not isinstance(info.get("hl_meta"), dict):
        if obligation and obligation.get("phase") == "ensures-return":
            rnm = obligation.get("run") or "out"
            off = obligation.get("offset")
            pos = ", symbolic offset" if off == "symbolic" else (f", byte offset {off}" if off is not None else "")
            return [f"  obligation site: ensures-return (run `{rnm}`{pos})"]
        return []
    loops = info["hl_meta"].get("loops") or []
    asm_s = (row.get("asm") or "").strip() if row else ""
    notes = []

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
            lp = _boundary(info, row, 'loops', obligation.get('pc'))
            if lp is None:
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
            return notes
        if ph in ("join-entry", "join-merge"):
            jn = _boundary(info, row, 'joins', obligation.get('pc'))
            jn_desc = f"`join` at line {jn['line']}" if jn else (f"`join` at line {ob_ln}" if ob_ln else "`join`")
            ph_txt = "first arrival at" if ph == "join-entry" else "later arrival at"
            cl_s = _fmt_place_fact(jn, obligation.get("idx")) if jn and okind in ("maintains", "assume") else None
            if okind == "assume":
                clause = cl_s or "the invariant"
                notes.append(f"  obligation site: {jn_desc} — while assuming {clause} for the shared continuation")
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

    if not row:
        return []

    # Without phase metadata a source line can identify a loop, not which
    # invariant failed or whether the prover had reached a second iteration.
    jump = re.match(r"^(?:jmp|b)\s+(@(?:while|for)_\d+)\b", asm_s)
    lp = _find_loop_by_label(jump[1]) if jump else next(
        (loop for loop in loops if loop['line'] == row.get('line')), None)
    if lp and (jump or 'at the place' in reason or 'does not drop' in reason or arith):
        site = 'loop back-edge' if jump or 'does not drop' in reason else 'loop header'
        notes.append(f"  obligation site: {site} of `{lp['kind']}` loop at line {lp['line']}")
        clauses = _fmt_loop_clauses(lp)
        if clauses:
            notes.append(f"  loop clauses (line {lp['line']}): {clauses}")
        return notes
    if asm_s == 'ret' and loops:
        return ['  obligation site: function return']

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
    # A question about cases or definitions at a call cannot come from `requires`, which holds linear
    # comparisons only. It comes from evaluating the callee's `ensures` with this call's arguments.
    called = called or _called(asm_s, tail=True)
    if called and ((arith or {}).get("kind") in ("compare", "below") or reason.lstrip().startswith("need spec")):
        notes.append(
            f"  obligation site: call to `{called}` — the question comes from evaluating `{called}`'s `ensures` for this call. "
            "A `spec fn` call that is the whole right side of `==` is taken by name; a call inside arithmetic is opened here."
        )
        if (arith or {}).get('kind') in ('compare', 'below'):
            notes.append("  A case split at return cannot decide an earlier comparison at a call.")
        return notes

    return notes


def _demangle_module_names(text, info=None):
    """In what the tool says, give names their form in the source, from `pretty_names`: `alias.name` for `m1__name`, and
    `alias` for a function that is called by its contract. Without that table, `m1__name` is `name`."""
    if not text or not re.search(r"\b(m\d+_|accord)_", text):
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
    reason, path_info = _parse_path_meta(reason)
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
                join = _boundary(info, row, 'joins', obligation.get('pc'))
            line = join["line"] if join else row["line"]
            near = 'nearest mapped line ' if row['pc'] != pc else ''
            out.append(f"refused in {fn_sym} ({near}{rel}:{line}, pc +0x{pc:x}):")
            if join is None and row.get("hl_src"):
                out.append(f"  {row['line']:4d} | {row['hl_src']}")
                out.append(f"       | lowered: {row['asm']}")
            elif join is None:
                out.append(f"  {row['line']:4d} | {row['typed']}")
                if row["asm"] != row["typed"]:
                    out.append(f"       | expanded: {row['asm']}")
            # A function-wide allocation map is not a live register map at
            # this PC. `advise --asm` shows it separately from the obligation.
            if not info.get('hl_meta') and info.get('regs'):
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
        out[0] = out[0].replace('refused', 'sampled step', 1)
        out.insert(0, 'no proof found. Search limit reached. This step is not evidence that a fact is missing.')
    arith = parse_arithmetic_need(reason, target, info, contract)
    place = _place_context(info, row, obligation)
    if search_limited and obligation:
        site = f"  sampled site: {obligation['phase']} {obligation.get('kind', '')}".rstrip()
        for field in ('idx', 'run', 'offset'):
            if field in obligation:
                site += f" {field}={obligation[field]}"
        out.append(site)
        idx = obligation.get('idx')
        if (place and obligation.get('kind') in ('maintains', 'assume') and idx is not None
                and idx < len(place['facts'])):
            out.append('  sampled clause: ' + place['facts'][idx][1])
    elif not search_limited:
        out.extend(_obligation_site_notes(reason, target, info, row, arith, contract=contract, obligation=obligation))
    if obligation and obligation.get('boundary'):
        boundary = _fmt_lin_expr(obligation['boundary'], _var_labels(target, contract))
        side = 'start at or after' if obligation['kind'] == 'prefix' else 'end at or before'
        index = int(obligation['run'])
        outputs = list(dict.fromkeys(v.get('name') for v in (_cget(contract, 'leaves') or ()) if isinstance(v, dict)))
        run = f'{index}, {outputs[0]}' if index == 0 and len(outputs) == 1 and outputs[0] else str(index)
        out.append(f"  context: active output {obligation['kind']} (run {run}): "
                   f"a store to this run must {side} byte offset {boundary}")
    if obligation and obligation.get('definitions'):
        out.append('  Definition path: ' + ' -> '.join(obligation['definitions']))
    if path_info and not search_limited:
        out.extend(_format_path_notes(path_info, target, info, contract))
    raw_lines = reason.strip().splitlines()
    contracts = _contracts_map(spec_text) if spec_text else {}
    if arith is not None:
        kind = arith['kind']
        if kind == 'compare':
            if not search_limited:
                out.append(f"  need compare (the prover did not settle the comparison from {arith['total_facts']} inequalities in context)")
            for comparison in arith['comparisons']:
                a, b = comparison['left'], comparison['right']
                if search_limited:
                    out.append(f"  sampled comparison at this step: {a} versus {b}")
                else:
                    out.append('  cannot decide: ' + _comparison_text(comparison))
        elif kind == 'below':
            if not search_limited:
                out.append('  need below')
            label = 'sampled comparison at this step' if search_limited else 'which case'
            out.extend(f'  {label}: {g}' for g in arith['goals'])
        elif kind in _PROOF_CHOICES:
            label = 'sampled choice' if search_limited else 'need'
            out.append(f'  {label} {kind} ({_PROOF_CHOICES[kind]})')
            out.extend(f'    {g}' for g in arith['goals'])
        else:
            if not search_limited:
                out.append(f"  need {kind} (arithmetic fact not shown from {arith['total_facts']} inequalities in context)")
            for g in arith['goals']:
                out.append(f"  sampled goal at this step: {g}" if search_limited else f"  cannot show: {g}")
        if not search_limited and kind in ('compare', 'below'):
            # Use actual input names, not words scraped from a printed comparison.
            regs = REG_NAMES_ARM if target == 'arm64' else REG_NAMES_X86
            names = _entry_names(target, contract)
            gvars = {names[r] for row in arith['raw_goals'] for r, a in zip(regs, row[1:]) if a and r in names}
            spec_hits = _matching_spec_comparisons(spec_text, arith['raw_goals'], contract, goal_vars=gvars)
            if spec_hits:
                noun = 'comparison' if kind == 'compare' else 'condition'
                out.append(f"  possible spec {noun}(s) (heuristic text match):")
                out.extend(f"    {sh}" for sh in spec_hits)
        if arith.get("var_origins"):
            out.append("  where:")
            for vo in arith["var_origins"]:
                out.append(f"    {vo}")
            elements = set(re.findall(r'(?m)^vo \d+ call (__ode2_elem_\w+)\(', reason))
            if elements and spec_text:
                for name, line in _spec_body_lines(spec_text):
                    if name in elements and not line.startswith('spec fn ') and line not in ('{', '}'):
                        body = line if len(line) <= 180 else line[:177] + '...'
                        out.append(f"    body of `{name}`: {body}")
                        elements.remove(name)
        if arith["relevant_facts"]:
            out.append("  relevant facts:")
            for f in arith["relevant_facts"]:
                out.append(f"    {f}")
    else:
        spec_need = parse_spec_need(reason, target, info, contract)
        if spec_need is not None:
            if not search_limited:
                out.append(f"  {spec_need['header']}")
            if spec_need["goal"]:
                label = 'sampled specification goal' if search_limited else 'specification goal to show'
                out.append(f"  {label}: {spec_need['goal']}")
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
            label = 'sampled call' if search_limited else 'need held'
            if calls:
                out.append(f"  {label}: {calls['needed']}")
                out.extend(f"    held {i}: {call}" for i, call in enumerate(calls['held']))
                if not calls['held']:
                    out.append("    no call values held")
            else:
                out.append(f"  {label}: no match found among {n_held} held value(s)")
        elif search_limited and raw_lines and raw_lines[0].startswith('need '):
            out.append('  sampled request: ' + raw_lines[0])
        else:
            for line in raw_lines:
                line = line.replace('a read of the frame where nothing was written',
                                    'the proof has no value for this frame read')
                out.append('  ' + _input_detail(line, row, contracts))
    if not search_limited:
        hint = _diagnostic_hint(reason, target, info, contract, row, arith=arith,
                                contracts=contracts, obligation=obligation)
        if hint:
            out.append(f"  {hint}")
    phase = (obligation or {}).get('phase')
    returning = phase in ('returns', 'ensures-return') or (not phase and (row or {}).get('asm') == 'ret')
    if not (search_limited and returning):
        out.extend(_place_lines(place))
    return _demangle_module_names("\n".join(out), info), arith


def _source_stop(message, by_sym, pc, fn, reason, target, contract, spec_text):
    """Keep the counter that stopped the search separate from its example question."""
    limited = 'search budget exceeded' in message
    text, arith = format_source_diagnostic(by_sym, pc, fn, reason, target, contract, spec_text,
                                           search_limited=limited)
    info = by_sym.get(fn)
    reason, site = _parse_obligation_meta(reason)
    selected = dict(function=fn, pc=pc, site=site, search_limited=limited,
                    request=reason.partition('\n')[0], arithmetic=arith,
                    spec=parse_spec_need(reason, target, info, contract))
    if limited:
        count = re.search(r'search budget exceeded after ([^;)\n]+)', message)
        if count:
            selected['limit'] = count[1]
            title, _, sample = text.partition('\n')
            text = f'{title}\n  search budget exceeded after {count[1]}\n{sample}'
    calls = _held_calls(reason, target, info, contract)
    if calls:
        selected['calls'] = calls
    row = next((r for r in (info or {}).get('line_map', ()) if r['pc'] == pc), None)
    place = _place_context(info, row, site)
    if place:
        selected['place'] = place
    return text, selected


def _comparison_text(comparison):
    a, b = comparison['left'], comparison['right']
    return ' or '.join(f'{a} {op} {b}' for op in comparison['cases']) + '?'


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
            kind = arith['kind']
            if kind in _PROOF_CHOICES:
                short_why = f'need {kind}: {_PROOF_CHOICES[kind]}'
                if arith['goals']:
                    short_why += ': ' + '; '.join(arith['goals'])
            elif kind == 'below':
                short_why = 'need below: ' + ' '.join(arith['goals'])
            elif kind == 'compare' and arith['comparisons']:
                short_why = 'need compare: ' + _comparison_text(arith['comparisons'][0])
            else:
                g0 = arith['goals'][0] if arith['goals'] else ''
                short_why = f"need {kind}: cannot show {g0}" if g0 else f"need {kind}"
            group_key = None
        else:
            sn = parse_spec_need(reason, target, info, contract)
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

    # Show identical explanations once, keeping each distinct source site.
    seen_hints = set()
    for block in reversed(rendered):
        e = block['entry']
        if e['hint'] in seen_hints:
            e['hint'] = ''
        else:
            seen_hints.add(e['hint'])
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


def _source_costs(top, progs, lmaps, target, spec_text, *, arch, all_archs, do_trace, align, arg_overrides, budgets):
    """One report for the selected source entry, whether or not the author asked for a proof."""
    import estimate
    sym = top['symbol']
    static = estimate.static_analyze(progs[sym], target, arch, lmaps[sym], top['frame'], all_archs=all_archs)
    memory = None
    if do_trace or arg_overrides:
        regs, mem = default_args_from_spec(spec_text, sym, target, align=align)
        regs.update(arg_overrides or {})
        trace = estimate.trace_call(progs, sym, target, arch, init_regs=regs, init_mem=mem, line_maps=lmaps)
        memory = estimate.analyze_memory(trace, target, arch, top['frame'])
    limits = {**(top.get('budget') or {}), **(budgets or {})}
    return dict(static=static, memory=memory, budgets=limits,
                budget_errors=estimate.check_budgets(static, memory, limits),
                advice_text=estimate.format_report(sym, static, memory))


def run_check(src_path, fn_names=None, arch=None,
              do_trace=False, align=0, arg_overrides=None, budgets=None, target=None, stores=(),
              *, verifier='odeverify', as_helper=False, search=None, all_archs=False):
    """Compile -> prove -> verify via `odeverify` -> optional performance & memory advice.
    Returns a structured dict with verdict (`shown`, `no proof found` or `refused with a proof`; None where a function is
    called by its contract, with those contracts in `requires`),
    timings, diagnostics mapped to source lines, decoded arithmetic goals, and advice."""
    import built, estimate, ode_audit, ode_unified, prove, refute_conc, statement
    if verifier not in ('odeverify', 'both'):
        raise ValueError('source checks use odeverify or both')
    t0 = time.time()
    parsed = _source_module(src_path, fn_names, target, stores, as_helper)
    resolved_target, compiled = compile_source(src_path, fn_names, target=target, stores=stores, parsed=parsed)
    t_compile = time.time() - t0
    by_sym = {info["symbol"]: info for info in compiled}

    spec_text, _ = ode_unified.extract_spec(parsed, target_key=target or resolved_target, include_calling=True,
                                           fn_names=[x['name'] for x in compiled], src=src_path)
    called = {sym for info in compiled for sym in ode_audit._called_symbols(info['elf'])}
    assumed = ode_audit.assumed({sym: text for sym, text in parsed['contracts'].items() if sym in called}, spec_text)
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
            numbers = prove.prove(spec_text, targets, st_path, pf_path, search=search, assumed=assumed)
            t_prove = time.time() - t1
        except SystemExit as exc:
            t_prove = time.time() - t1
            pc, fn_sym, raw = prove.locate_failure(st_path, pf_path, str(exc))
            diag, selected = _source_stop(str(exc), by_sym, pc, fn_sym, raw, target, contracts.get(fn_sym), spec_text)
            ref = None
            probe_sym = fn_sym if fn_sym in progs else compiled[-1]["symbol"]
            if probe_sym in progs:
                ref = refute_conc.refute_function(progs, probe_sym, spec_text, target, line_maps=lmaps)
                probe = _demangle_module_names(refute_conc.format_refutation(ref, probe_sym), by_sym[probe_sym])
                if ref['status'] == 'FALSE':
                    diag = probe + '\n' + diag.removeprefix('no proof found. ')
                else:
                    diag += '\n' + probe
            counterexample = ref and ref['status'] == 'FALSE'
            return {
                "verdict": 'refused with a proof' if counterexample else 'no proof found',
                "stop_cause": ('counterexample' if counterexample else
                               'search_limit' if selected['search_limited'] else 'proof_stop'),
                "selected": selected,
                "target": target,
                "compile_s": round(t_compile, 3),
                "prove_s": round(t_prove, 3),
                "verify_s": 0.0,
                "pc": pc,
                "fn": fn_sym,
                "arithmetic": selected['arithmetic'],
                "refutation": ref,
                "diagnostic": diag,
                "raw": str(exc),
            }

        # Both readers get exactly the same private producer records. No
        # object is exported; library delivery still goes through pack/audit.
        t2 = time.time()
        with open(st_path, 'rb') as f:
            asked = statement.question(work_dir, statement.records(f.read()), pf_path, assumed=assumed)
        commands = {'odeverify': [verify_exe]}
        if verifier == 'both':
            commands['verify2'] = ode_audit._find_verify2()
        checked = {}
        for name, command in commands.items():
            vr = subprocess.run([*command, *asked], capture_output=True, text=True)
            checked[name] = dict(ok=vr.returncode == 0 and statement.accepted(vr.stdout, assumed),
                                 output=(vr.stdout + vr.stderr).strip())
        t_verify = time.time() - t2
        if not all(v['ok'] for v in checked.values()):
            failure = dict(verdict='no proof found', target=target, verifiers=checked,
                           raw=checked['odeverify']['output'], compile_s=round(t_compile, 3),
                           prove_s=round(t_prove, 3), verify_s=round(t_verify, 3))
            if verifier == 'both' and checked['odeverify']['ok'] != checked['verify2']['ok']:
                return dict(failure, stop_cause='verifier_disagreement',
                            diagnostic='verifiers disagree on the selected proof: ' +
                            ' | '.join(f"{k}: {v['output']}" for k, v in checked.items()))
            pc, fn_sym, loc_msg = prove.locate(st_path, pf_path)
            diag, arith = format_source_diagnostic(
                by_sym, pc, fn_sym, loc_msg or failure['raw'], target=target, contract=contracts.get(fn_sym), spec_text=spec_text,
            )
            probe_sym = fn_sym if fn_sym in progs else compiled[-1]["symbol"]
            ref = refute_conc.refute_function(progs, probe_sym, spec_text, target, line_maps=lmaps) if probe_sym in progs else None
            if ref is not None:
                diag = diag + "\n" + refute_conc.format_refutation(ref, probe_sym)
            if ref and ref['status'] == 'FALSE':
                failure['verdict'] = 'refused with a proof'
            return dict(failure, stop_cause='evidence_rejected', pc=pc, fn=fn_sym,
                        arithmetic=arith, refutation=ref, diagnostic=diag)

        return {
            "verdict": None if assumed else "shown",
            **({"requires": [sym.removeprefix("accord_") for sym in assumed]} if assumed else {}),
            "target": target,
            "functions": [info["symbol"] for info in compiled],
            "verifiers": checked,
            "code_bytes": {info["symbol"]: info["code_bytes"] for info in compiled},
            "proof_bytes": os.path.getsize(pf_path),
            "proof_runs": numbers,
            "compile_s": round(t_compile, 3),
            "prove_s": round(t_prove, 3),
            "verify_s": round(t_verify, 3),
            "top_symbol": compiled[-1]['symbol'],
            **_source_costs(compiled[-1], progs, lmaps, target, spec_text, arch=arch, all_archs=all_archs,
                            do_trace=do_trace, align=align, arg_overrides=arg_overrides, budgets=budgets),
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


def assembly_listing(src_path, target, parsed, top):
    """The compiler's listing alone; neither a pipeline estimate nor a proof."""
    import ode_hl, ode_unified
    fn = parsed['fns_by_name'][top['name']]
    impl = ode_unified._select_impl(fn, target, src_path)
    if impl and impl.get('hl_meta') is not None:
        return ode_hl.format_asm_report(top['name'], impl['hl_meta'], top.get('line_map'))
    rows = [f"    +0x{r['pc']:03x} ({r['len']:2d}B)  {r['asm']}" for r in top.get('line_map', [])]
    return f"emitted assembly ({top['name']}, {target}):\n" + "\n".join(rows)


def _source_advice(src_path, fn_name=None, arch=None, do_trace=False, align=0,
                   arg_overrides=None, budgets=None, target=None, all_archs=False,
                   show_asm=False, show_lanes=False, stores=(), as_helper=False):
    """Compile and run static + optional memory/SIMD-lane advice without invoking Lean."""
    import estimate, ode_unified, refute_conc
    names = [fn_name] if fn_name else None
    parsed_u = _source_module(src_path, names, target, stores, as_helper)
    target, compiled = compile_source(src_path, names, target=target, stores=stores, parsed=parsed_u)
    top = compiled[-1]
    top_sym = top['symbol']
    asm_text = assembly_listing(src_path, target, parsed_u, top) if show_asm else None
    spec_text = None
    if show_lanes or do_trace or arg_overrides:
        spec_text, _ = ode_unified.extract_spec(parsed_u, target_key=target, include_calling=True,
                                                fn_names=[x['name'] for x in compiled], src=src_path)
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
        report = _source_costs(top, progs, lmaps, target, spec_text, arch=arch, all_archs=all_archs,
                               do_trace=do_trace, align=align, arg_overrides=arg_overrides, budgets=budgets)
        lanes_text = None
        if show_lanes and spec_text:
            ref_res = refute_conc.refute_function(progs, top_sym, spec_text, target, line_maps=lmaps)
            trace = refute_conc.lane_trace(progs, top_sym, spec_text, target, lmaps, numbers=ref_res.get("numbers"))
            if trace == []:
                trace = [f"SIMD lane trace ({top_sym}, {target}): no instruction leaves a word of an argument in a vector register"]
            lanes_text = "\n".join((trace or []) + [refute_conc.format_refutation(ref_res, top_sym)])
        report['advice_text'] = '\n\n'.join(s for s in (asm_text, report['advice_text'], lanes_text) if s)
        return dict(report, target=target, symbol=top_sym, asm_text=asm_text, lanes_text=lanes_text)


def run_refute(src_path, fn_names=None, cases=16, seed=1, target=None, stores=(), *, as_helper=False):
    """Compile and run table-driven concrete counterexample probes (no Lean needed)."""
    import estimate, ode_unified, refute_conc
    parsed = _source_module(src_path, fn_names, target, stores, as_helper)
    resolved_target, compiled = compile_source(src_path, fn_names, target=target, stores=stores, parsed=parsed)
    spec_text, _ = ode_unified.extract_spec(parsed, target_key=target or resolved_target, include_calling=True,
                                           fn_names=[x['name'] for x in compiled], src=src_path)
    with tempfile.TemporaryDirectory() as td:
        progs = {}
        for info in compiled:
            sym = info["symbol"]
            op = os.path.join(td, f"{sym}.o")
            with open(op, "wb") as f:
                f.write(info["elf"])
            _, dec = estimate.decode_object(op, sym, resolved_target)
            progs[sym] = dec
        lmaps = {info['symbol']: info['line_map'] for info in compiled}
        results = {}
        for info in compiled:
            if fn_names and info['name'] not in fn_names:
                continue
            sym = info["symbol"]
            results[sym] = refute_conc.refute_function(progs, sym, spec_text, resolved_target,
                                                       cases=cases, seed=seed, line_maps=lmaps)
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
    p.add_argument("--trace", action="store_true", help="trace one sample input and estimate the call including helpers")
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
            raise ValueError("a proof must come from the library's .accord.proof section")
        if cmd in ('check', 'advise'):
            options = dict(target=req.get('target'), arch=req.get('arch'), all_archs=bool(req.get('all_archs')),
                           do_trace=bool(req.get('trace')), align=int(req.get('align', 0)),
                           arg_overrides=req.get('args') or None, budgets=req.get('budgets') or None,
                           stores=req.get('store') or (), as_helper=bool(req.get('as_helper')))
        if cmd == "check":
            if req.get("out") is not None:
                raise ValueError("check does not write objects; use pack")
            res = run_check(req["source"], fn_names=req.get("fn"), **options,
                            verifier=req.get('verifier', 'odeverify'))
            import ode_audit
            return {"ok": ode_audit.holds(res) and not res.get("budget_errors"), "result": _json_safe(res)}
        if cmd == "advise":
            res = run_advise(req["source"], fn_name=req.get("fn"), **options,
                             line=req.get("line"), expect_contract=req.get("expect_contract"),
                             show_asm=bool(req.get("asm")), show_lanes=bool(req.get("lanes")))
            ok = res["verdict"] == "shown" if "verdict" in res else not res["budget_errors"]
            return {"ok": ok, "result": _json_safe(res)}
        if cmd == "refute":
            target, res = run_refute(req["source"], fn_names=req.get("fn"),
                                     cases=int(req.get("cases", 16)), seed=int(req.get("seed", 1)),
                                     target=req.get("target"), stores=req.get("store") or (), as_helper=bool(req.get('as_helper')))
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


def _archive(args, data, needs, order=None, *, publish=False):
    import ode_link
    receipt = ode_link.audit(data, needs, order, verifier=args.verifier or 'both')
    ok = receipt['verdict'] == 'shown' if order is None else (
        receipt['verdict'] is None and bool(receipt.get('requires')))
    if ok and publish:
        ode_link.publish(args.out, data)
    if args.json:
        print(json.dumps(receipt, indent=2, sort_keys=True))
    else:
        print(f"{receipt['kind'].upper()}: {args.out if publish else args.binary}")
        print(f"  BLAKE3(binary): {receipt['binary_b32']}")
        if 'target' in receipt:
            print(f"  TARGET: {receipt['target']}")
        for member in receipt['members']:
            print(f"  MEMBER: {member['contract_b32']} ({member['coverage']['instructions']} instructions)")
        if not ok:
            print('\n'.join(receipt['errors']), file=sys.stderr)
        elif order is not None:
            print(f"  EXECUTABLE CONTRACT: {receipt['contract_b32']}")
            print(f"  ENTRY: {receipt['entry_instructions']} instructions, {receipt['entry_proof_bytes']} proof bytes")
            for cid in receipt['requires']:
                print('  REQUIRES:', cid)
            print('  CONDITIONAL: runner proof checked; the library is still required. Not an executable.')
        else:
            print('  VERDICT: shown')
    return 0 if ok else 1


def _library(source, target, needs, stores, verifier):
    """Pack each C export with its reachable code. No runner inputs are needed."""
    import ode_audit, ode_canon, ode_link, ode_unified, odec
    arch = target.replace('-', '_')
    view = ode_unified.parse_unified(odec.read_source(source), source, target=arch, stores=stores, verifier=verifier)
    units = {}
    with tempfile.TemporaryDirectory() as tmp:
        for i, f in enumerate(view['root_fns']):
            if not f['extern_c']:
                continue
            path = os.path.join(tmp, f'{i}.o')
            result = ode_audit.pack_verified(source, path, target=arch, fn_name=f['name'], c_abi=True,
                                              parsed_override=view, verifier=verifier)
            if result['verdict'] != 'shown':
                raise ValueError(f"{f['name']}: " + '; '.join(result['errors']))
            symbol = ode_canon.accord_symbol(result['contract_b32'])
            if symbol not in needs or symbol in units:
                raise ValueError(f"{f['name']}: extra or duplicate contract {symbol}")
            with open(path, 'rb') as fobj:
                units[symbol] = fobj.read()
    if needs.keys() != units.keys():
        raise ValueError('missing exports: ' + ', '.join(sorted(needs.keys() - units.keys())))
    return ode_link.archive(units.values())


def _pack_archive(args):
    import ode_link
    if (not args.target or args.fn or args.c_abi or args.glossary_out or args.show_search or args.search_summary):
        raise ValueError('pack --contract DIR takes --target and packs all extern "C" functions')
    needs = ode_link.orders(args.contract)
    library = _library(args.source, _norm_target(args.target, 'exec'), needs, args.store, args.verifier or 'both')
    return _archive(args, library, needs, publish=True)


def _linked(args, result):
    import ode_audit
    print(json.dumps(_json_safe(result), indent=2, sort_keys=True) if args.json else ode_audit.format_audit_report(result))
    return 0 if result['verdict'] == 'shown' else 1


def _run_build_exec(args):
    import ode_audit, ode_exec_prove, ode_link
    target = _norm_target(args.target, 'exec')
    arch = _norm_target(target)
    if args.preset == 'filter':
        if args.cmd != 'build-runner':
            raise ValueError('--preset filter is only supported by `build-runner`')
        order = Path(args.contract).read_bytes()
        needs = ode_link.orders(args.requires)
        runner = ode_exec_prove.filter_runner(target, needs, order)
        return _archive(args, runner, needs, order, publish=True)
    stream = args.preset == 'b3stdin-stream'
    suffix = '_stream' if stream else ''
    examples = Path(ROOT)/'examples'/'b3stdin'
    stores = [os.path.join(ROOT, 'std'), *args.store]
    order = Path(args.contract or examples/f'carol_b3stdin{suffix}_{arch}.acc').read_bytes()
    folder = args.requires if args.cmd == 'build-runner' else examples/'orders'/('stream' if stream else '1k')/arch
    needs = ode_link.orders(folder)
    with tempfile.TemporaryDirectory() as tmp:
        formatter = Path(tmp)/'hex.o'
        r = ode_audit.pack_verified(str(examples/'bob_hex.ode'), str(formatter), fn_name='hex64_nl',
                                    target=arch, c_abi=True, stores=stores, verifier=args.verifier)
        if r['verdict'] != 'shown':
            raise ValueError('; '.join(r['errors']))
        runner = ode_exec_prove.runner(target, needs, order, stream, formatter.read_bytes())
    if args.cmd == 'build-runner':
        return _archive(args, runner, needs, order, publish=True)
    alt = '_alt' if args.impl == 'alt' else ''
    source = str(examples/f'alice_blake3{suffix}{alt}.ode')
    library = _library(source, target, needs, stores, args.verifier)
    _, result = ode_link.link(library, runner, needs, order, args.out, verifier=args.verifier)
    return _linked(args, result)


def _run_link(args):
    import ode_audit, ode_link
    res = ode_link.join([Path(f).read_bytes() for f in args.objects], args.out, verifier=args.verifier)
    print(json.dumps(_json_safe(res), indent=2, sort_keys=True) if args.json else ode_audit.format_audit_report(res))
    return 0 if ode_audit.holds(res) else 1


def _run_link_exec(args):
    import ode_link
    needs = ode_link.orders(args.requires)
    order = Path(args.contract).read_bytes()
    lib_bytes = Path(args.library).read_bytes()
    if lib_bytes.startswith(b'\x7fELF'):
        lib_bytes = ode_link.archive([lib_bytes])
    _, result = ode_link.link(lib_bytes, Path(args.runner).read_bytes(),
                              needs, order, args.out, verifier=args.verifier)
    return _linked(args, result)


def main(argv=None):
    ap = argparse.ArgumentParser(prog="ode_tool.py", description="Integrated Ode 2.0 compiler, prover, verifier runner, and advisor.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_chk = sub.add_parser("check", help="compile, prove, verify via odeverify, and print advice")
    p_chk.add_argument("source", help="Ode 2.0 .ode source file")
    p_chk.add_argument("--fn", action="append", default=None, help="function name(s) in source (default: all)")
    p_chk.add_argument('--verifier', choices=('odeverify', 'both'), default='odeverify')
    p_chk.add_argument("--target", default=None, help="target architecture (e.g. x86_64, arm64) for multi-target .ode")
    _add_common_flags(p_chk)

    p_adv = sub.add_parser("advise", help="estimate costs from source or inspect a proof from a binary")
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
    for p in (p_chk, p_adv, p_ref):
        p.add_argument('--as-helper', action='store_true', help='treat the selection as private Ode callees')

    sub.add_parser("serve", help="persistent JSON-lines worker on stdin/stdout (keeps tables and Python warm)")

    p_hsh = sub.add_parser("hash", help="print the 52-char lowercase base-32 BLAKE3-256 module digest of .ode file(s)")
    p_hsh.add_argument("files", nargs="+", help=".ode module file(s) to hash")

    p_can = sub.add_parser("canon", help="extract/canonicalize a contract to nameless .acc and print its 52-char BLAKE3 ID")
    p_can.add_argument("spec", help="Ode 2.0 .ode source file or Accord .acc contract file")
    p_can.add_argument("--contract", "--fn", dest="contract", default=None, help="function/contract name (required if file defines multiple)")
    p_can.add_argument("--target", default=None, help="target architecture (x86_64, arm64) for multi-target .ode")
    p_can.add_argument("--store", "-S", action="append", default=[], help="directory to search for content-addressed `use` modules (repeatable)")
    p_can.add_argument("--to-exec", action="store_true", help="derive a canonical `executable { ... }` .acc contract from a filter library contract")
    p_can.add_argument("--max-stdin", type=int, default=None, help="override `requires stdin.len <= N` for `--to-exec`")
    p_can.add_argument("--stack", type=int, default=None, help="override `stack(N)` budget for `--to-exec`")
    p_can.add_argument("--out", default=None, help="write canonical .acc to this exact file path")
    p_can.add_argument("--out-dir", default=None, help="write hash-named <52-char-b32>.acc file into this directory")
    p_can.add_argument("--glossary-out", default=None, help="write author-name glossary JSON to this path")
    p_can.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_pck = sub.add_parser("pack", help="compile .ode, bind symbol to accord_<52-char-b32>, embed .accord and .accord.proof, and audit")
    p_pck.add_argument("source", help="Ode 2.0 .ode source file")
    p_pck.add_argument("--out", required=True, help="object or archive with embedded proof")
    p_pck.add_argument("--contract", metavar="DIR", help="pack all C exports into an archive against this set of .acc files")
    p_pck.add_argument("--fn", default=None, help="function name in source (default: last in source)")
    p_pck.add_argument("--target", default=None, help="target architecture (x86_64, arm64) for multi-target .ode")
    p_pck.add_argument("--store", "-S", action="append", default=[], help="directory to search for content-addressed `use` modules (repeatable)")
    p_pck.add_argument("--c-abi", action="store_true", help="export the packed entry function with the C ABI for C/Rust FFI callers")
    p_pck.add_argument("--glossary-out", default=None, help="write separate author glossary JSON")
    p_pck.add_argument("--verifier", choices=("odeverify", "verify2", "both"), help="default: both for archives, odeverify for objects")
    p_pck.add_argument("--show-search", action="store_true", help="report proof discovery and trimming; with --json include every query")
    for p in (p_pck, p_chk):
        p.add_argument("--search-summary", action="store_true", help="include per-function counts without query transcripts in JSON")
    p_pck.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_aud = sub.add_parser("audit", help="check an object, archive or static Linux executable against a contract")
    p_aud.add_argument("binary", help="object, archive or static Linux executable to audit")
    p_aud.add_argument("--expect-contract", default=None, help="full 52-char lowercase base-32 BLAKE3 contract ID")
    p_aud.add_argument("--contract", help="expected .acc file or directory of library contracts")
    p_aud.add_argument("--requires", metavar="PATH", help="an .acc file, or a directory of them: the contracts that the functions it "
                       "calls, and has not, are assumed to keep")
    p_aud.add_argument("--glossary", default=None, help="optional local glossary JSON for --show-contract rendering")
    p_aud.add_argument("--show-contract", action="store_true", help="print the verified canonical contract")
    p_aud.add_argument("--verifier", choices=("odeverify", "verify2", "both"), help="default: both for archives, odeverify otherwise")
    p_aud.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_lnk = sub.add_parser("link", help="put an object and those it requires into one object, and verify that")
    p_lnk.add_argument("objects", nargs="+", help="the object whose contract the result keeps, then those that keep what it requires")
    p_lnk.add_argument("--out", required=True, help="output object")
    p_lnk.add_argument("--verifier", choices=("odeverify", "verify2", "both"), default="both")
    p_lnk.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_bex = sub.add_parser("build-exec", help="build, link and verify a standalone static Linux ELF64 executable")
    p_bex.add_argument("--impl", choices=("primary", "alt"), default="primary", help="BLAKE3 implementation")
    p_run = sub.add_parser("build-runner", help="prove the runner against a library order before delivery")
    p_lex = sub.add_parser("link-exec", help="verify two deliveries, link and verify the closed executable")
    p_lex.add_argument("--runner", required=True, help="runner archive from build-runner")
    p_lex.add_argument("--library", required=True, help="library archive (.a) or single packed object (.o)")
    p_bex.add_argument("--preset", choices=("b3stdin-stream", "b3stdin-1k"), default="b3stdin-stream")
    p_run.add_argument("--preset", choices=("b3stdin-stream", "b3stdin-1k", "filter"), default="b3stdin-stream")
    for p in (p_bex, p_run):
        p.add_argument("--target", default="x86-64", help="Linux target: x86-64 or arm64")
        p.add_argument("--store", "-S", action="append", default=[], help="extra module store directory")
    for p in (p_run, p_lex):
        p.add_argument("--requires", required=True, metavar="PATH", help="library contract .acc file or directory")
    for p in (p_run, p_lex, p_bex):
        p.add_argument("--contract", required=p != p_bex, help="chosen executable .acc")
        p.add_argument("--out", required=True, help="runner archive" if p == p_run else "Linux executable")
        p.add_argument("--verifier", choices=("odeverify", "verify2", "both"), default="both")
        p.add_argument("--json", action="store_true", help="emit machine-readable JSON output")

    p_st = sub.add_parser("spec-test", help="evaluate a `spec fn` in an Ode 2.0 .ode or Accord .acc file on concrete JSON inputs")
    p_st.add_argument("spec", help="Ode 2.0 .ode or Accord .acc file")
    p_st.add_argument("--call", required=True, help="definition name (canonical e.g. f0, or glossary name with --glossary)")
    p_st.add_argument("--arg", action="append", default=[], help="JSON-encoded argument (repeat for each parameter)")
    p_st.add_argument("--store", "-S", action="append", default=[], help="directory to search for content-addressed `use` modules (repeatable)")
    p_st.add_argument("--glossary", default=None, help="optional glossary JSON mapping canonical names to human names")

    p_el = sub.add_parser("export-lean", help="emit canonical .accord contract from an ELF64 .o or .acc file as a Mathlib-free Lean 4 module")
    p_el.add_argument("target", help="ELF64 .o object (with embedded .accord) or standalone .acc contract file")
    p_el.add_argument("--out", default=None, help="write Lean 4 module to this path (default: print to stdout)")
    p_el.add_argument("--namespace", default=None, help="Lean 4 namespace (default: OdeContract_<first-8-of-id>)")
    p_el.add_argument("--json", action="store_true", help="emit machine-readable JSON metadata")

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

    if hasattr(args, "target") and args.target is not None and args.cmd in ("check", "advise", "compare", "refute", "canon", "pack"):
        args.target = _norm_target(args.target, style="pack")
    if args.cmd in ('check', 'advise', 'compare'):
        options = dict(target=args.target, arch=args.arch, all_archs=args.all_archs,
                       do_trace=args.trace, align=args.align, arg_overrides=parse_arg_overrides(args.arg),
                       budgets=parse_budgets(args), stores=args.store)

    if args.cmd in ('build-exec', 'build-runner'):
        return _run_build_exec(args)
    if args.cmd == 'pack':
        if args.contract is not None:
            return _pack_archive(args)
        args.verifier = args.verifier or 'odeverify'

    if args.cmd == "link":
        return _run_link(args)
    if args.cmd == "link-exec":
        return _run_link_exec(args)

    if args.cmd == "hash":
        import ode_unified
        for fp in args.files:
            print(f"{ode_unified.module_hash_file(fp)}  {fp}")
        return 0

    if args.cmd == "export-lean":
        import ode_export_lean
        acc_text, cid, src_kind = ode_export_lean.extract_accord_from_path(args.target)
        ns = args.namespace or f"OdeContract_{cid[:8]}"
        lean_text = ode_export_lean.export_lean_text(acc_text, cid, namespace=ns)
        if args.out:
            Path(args.out).write_text(lean_text, encoding="utf-8")
        if args.json:
            payload = {
                "contract_id": cid,
                "symbol": f"accord_{cid}",
                "namespace": ns,
                "source_kind": src_kind,
            }
            if args.out:
                payload["out_path"] = args.out
            else:
                payload["lean"] = lean_text
            print(json.dumps(payload, indent=2, sort_keys=True))
            return 0
        if args.out:
            print(f"BLAKE3(contract): {cid}")
            print(f"NAMESPACE:        {ns}")
            print(f"WROTE:            {args.out}")
        else:
            sys.stdout.write(lean_text)
        return 0

    if getattr(args, 'search_summary', False) and (not args.json or getattr(args, 'show_search', False)):
        raise ValueError('--search-summary requires --json and excludes --show-search')
    if args.cmd in ('check', 'pack'):
        import prove
        search = prove.SearchCounts() if args.search_summary else ({} if getattr(args, 'show_search', False) else None)
    if args.cmd == "check":
        import ode_audit
        res = run_check(args.source, fn_names=args.fn, **options,
                        as_helper=args.as_helper, verifier=args.verifier, search=search)
        if args.json:
            if search is not None:
                for name, row in search.items():
                    row['function'] = name
                res['search'] = search
            print(json.dumps(_json_safe(res)))
            if not ode_audit.holds(res): return 1
            return 2 if res["budget_errors"] else 0
        if not ode_audit.holds(res):
            print(res["diagnostic"])
            return 1
        syms = ", ".join(res["functions"])
        print(f"{'conditional' if res.get('requires') else 'shown'}: {syms} (target {res['target']}, proof {res['proof_bytes']} B; "
              f"compile {res['compile_s']:.2f}s, prove {res['prove_s']:.2f}s, verify {res['verify_s']:.2f}s)")
        for cid in res.get('requires', ()):
            print(f"  requires a function that keeps {cid}")
        print(res["advice_text"])
        if res["budget_errors"]:
            for e in res["budget_errors"]:
                print("FAIL:", e)
            return 2
        return 0

    if args.cmd == "advise":
        res = run_advise(args.source, fn_name=args.fn, **options, show_asm=args.asm, show_lanes=args.lanes,
                         as_helper=args.as_helper, line=args.line, expect_contract=args.expect_contract)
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
        def variant(source):
            if args.verify:
                return run_check(source, fn_names=[args.fn] if args.fn else None, **options)
            return _source_advice(source, fn_name=args.fn, **options)

        ra, rb = variant(args.source_a), variant(args.source_b)
        sides = (('A', ra), ('B', rb))
        if args.json:
            print(json.dumps(_json_safe({'a': ra, 'b': rb})))
        elif args.verify:
            print(f"verdicts: A={ra['verdict']}, B={rb['verdict']}")
            for label, result in sides:
                if result['verdict'] != 'shown':
                    print(label + ':\n' + result['diagnostic'])
        if args.verify and any(result['verdict'] != 'shown' for _, result in sides):
            return 1
        errors = [f'{label}: {error}' for label, result in sides for error in result['budget_errors']]
        if not args.json:
            print(estimate.compare_reports(os.path.basename(args.source_a), ra['static'], ra['memory'],
                                           os.path.basename(args.source_b), rb['static'], rb['memory']))
            for error in errors:
                print('FAIL:', error)
        return 2 if errors else 0

    if args.cmd == "refute":
        import refute_conc
        target, results = run_refute(args.source, fn_names=args.fn, cases=args.cases,
                                     seed=args.seed, target=args.target, stores=args.store, as_helper=args.as_helper)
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
        if args.to_exec:
            res = ode_canon.exec_contract_from_lib(res["canonical"], max_stdin=args.max_stdin, stack=args.stack)
        out_path = None
        if args.out:
            out_dir = os.path.dirname(os.path.abspath(args.out))
            if out_dir:
                os.makedirs(out_dir, exist_ok=True)
            out_path = args.out
            with open(out_path, "w", encoding="utf-8") as of:
                of.write(res["canonical"])
        elif args.out_dir:
            os.makedirs(args.out_dir, exist_ok=True)
            out_path = os.path.join(args.out_dir, ode_canon.acc_filename(res["contract_id"]))
            with open(out_path, "w", encoding="utf-8") as of:
                of.write(res["canonical"])
        if args.glossary_out:
            with open(args.glossary_out, "w", encoding="utf-8") as gf:
                json.dump({"contract_id": res["contract_id"], "glossary": res["glossary"]}, gf, indent=2, sort_keys=True)
                gf.write("\n")
        if args.json:
            payload = dict(res)
            if out_path is not None:
                payload["acc_path"] = out_path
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
        try:
            res = ode_audit.pack_verified(
                args.source, args.out,
                fn_name=args.fn, target=args.target, glossary_out=args.glossary_out,
                c_abi=args.c_abi, stores=args.store, verifier=args.verifier, search=search,
            )
        except ode_audit.PackProofError as exc:
            by_sym = {exc.fn_sym: exc.info} if (exc.fn_sym and exc.info) else {}
            diag, selected = _source_stop(str(exc), by_sym, exc.pc, exc.fn_sym, exc.reason,
                                          exc.target, exc.contract, exc.spec_text)
            also_txt = format_also_proof_failures(
                exc.also_failures, target=exc.target, spec_text=exc.spec_text,
            )
            report = '\n'.join(s for s in (diag, exc.extra_note, also_txt) if s)
            counterexample = exc.reason.startswith('refused with a proof:')
            if args.json:
                result = {} if search is None else dict(search=search)
                result.update(diagnostic=report, selected=selected,
                              stop_cause=('counterexample' if counterexample else
                                          'search_limit' if selected['search_limited'] else 'proof_stop'),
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
        else:
            print(ode_audit.format_audit_report(res))
        return 0 if ode_audit.holds(res) else 1

    if args.cmd == "audit":
        import ode_audit, struct
        if args.glossary and not args.show_contract:
            raise ValueError("--glossary requires --show-contract")
        is_et_exec = False
        if os.path.isfile(args.binary):
            with open(args.binary, "rb") as _bf:
                _hdr = _bf.read(18)
                if _hdr.startswith(b'!<arch>\n'):
                    import ode_link
                    if not args.contract or args.expect_contract or args.show_contract:
                        raise ValueError('an archive needs --contract DIR or --contract FILE --requires DIR')
                    needs = ode_link.orders(args.requires if args.requires is not None else args.contract)
                    order = Path(args.contract).read_bytes() if args.requires is not None else None
                    return _archive(args, _hdr + _bf.read(), needs, order)
            is_et_exec = (
                len(_hdr) >= 18
                and _hdr[:4] == b"\x7fELF"
                and _hdr[4] == 2
                and _hdr[5] == 1
                and struct.unpack_from("<H", _hdr, 16)[0] == 2
            )
        args.verifier = args.verifier or 'odeverify'
        requires = []
        if args.requires is not None:
            import ode_link
            requires = [text.decode('utf-8') for text in ode_link.orders(args.requires).values()]
        if is_et_exec:
            import ode_exec
            if requires:
                raise ValueError('a program that runs has every function it calls: --requires is for an object or a runner archive')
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
                requires=requires,
            )
        glossary = None
        if args.glossary:
            with open(args.glossary, "r", encoding="utf-8") as gf:
                gdata = json.load(gf)
            glossary = gdata.get("glossary", gdata)
        if args.json:
            print(json.dumps(_json_safe(res), indent=2, sort_keys=True))
        else:
            print(ode_audit.format_audit_report(res, show_contract=args.show_contract, glossary=glossary))
        return 0 if ode_audit.holds(res) else 1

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
        if isinstance(exc, OSError) and exc.errno in (errno.ENOSPC, getattr(errno, 'EDQUOT', -1)):
            print('ode: workspace storage exhausted: check free bytes, file slots and quota', file=sys.stderr)
            return 2
        if isinstance(exc, (ValueError, FileNotFoundError)) or type(exc).__name__ in ("UnifiedErr", "Err"):
            print(f"ode: {exc}", file=sys.stderr)
            hint = _compile_error_hint(str(exc))
            if hint:
                print(f"  {hint}", file=sys.stderr)
            return 2
        raise


if __name__ == "__main__":
    sys.exit(_cli())
