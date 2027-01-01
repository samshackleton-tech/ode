#!/usr/bin/env python3
"""refute_conc: table-driven concrete counterexample finder ("FALSE, and here is the input")
for Ode functions on BOTH x86-64 and AArch64, running through core/conc.py on any host.

Relied on for nothing by the verifier (`accord-verify-lean`). When a proof fails, this tool quickly tests
edge-case and random concrete inputs against the specification to separate:
  - FALSE (concrete counterexample found: code or contract is wrong), from
  - not refuted (report how many admissible inputs ran, possibly none).
"""
import copy, os, random, re, struct, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "advice"), os.path.join(ROOT, "kcheck"),
          os.path.join(ROOT, "arm64"), os.path.join(ROOT, "core")):
    if d not in sys.path:
        sys.path.insert(0, d)
import estimate, ode

ARG_REGS_X86 = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
ARG_REGS_ARM = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
CALLEE_SAVED_X86 = ["rbx", "rbp", "r12", "r13", "r14", "r15"]
CALLEE_SAVED_ARM = ["x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29"]


def _to_int(v):
    if isinstance(v, bool):
        return 1 if v else 0
    return int(v)


def _to_int_list(v):
    return [_to_int(x) for x in v]


def _numbers(bs, wide):
    """The numbers of `wide` bytes each that these bytes are, the lowest byte first."""
    return [int.from_bytes(bytes(bs[i:i + wide]), "little") for i in range(0, len(bs), wide)]


def _parse_arg_kind(ptype):
    """A parameter of a contract as ('number',), or as ('bytes', how many elements: a number or the parameter that says it, the bytes of each)."""
    t = str(ptype).strip()
    if t == "number":
        return ("number",)
    m = re.fullmatch(r"(\w+)(?: \* (\d+))? bytes", t)
    if m:
        s = m.group(1)
        return ("bytes", int(s) if s.isdigit() else s, int(m.group(2) or 1))
    return ("unsupported", t)


def _expr_mentions(e, target):
    if isinstance(e, tuple):
        if len(e) == 2 and e[0] == "name" and e[1] == target:
            return True
        return any(_expr_mentions(x, target) for x in e)
    if isinstance(e, list):
        return any(_expr_mentions(x, target) for x in e)
    return False


_SPEC_CACHE = {}
_SPEC_CACHE_MAX = 8


def _get_spec_cached(spec_text):
    """Parse `spec_text` once and return an isolated per-call `ode.Spec` plus byte constants."""
    hit = _SPEC_CACHE.get(spec_text)
    if hit is None:
        base = ode.Spec(spec_text)
        bconsts = _spec_byte_constants_from_spec(base, spec_text)
        if len(_SPEC_CACHE) >= _SPEC_CACHE_MAX:
            _SPEC_CACHE.clear()
        _SPEC_CACHE[spec_text] = (base, bconsts)
    else:
        base, bconsts = hit
    spec = copy.copy(base)
    spec.deep = 0
    spec.fn_cache = {}
    spec.fuel = None
    return spec, bconsts


def _default_spec_fuel():
    raw = os.environ.get("ODE_PREFILTER_MAX_STEPS", "200000")
    try:
        v = int(raw)
        return v if v > 0 else None
    except ValueError:
        return 200000


def _eval_requires(spec, contract, env):
    N = ode.Numbers()
    return all(_asserted(spec, N, cond, env) for cond in (contract.get("asks") or ()))


def _extract_buf_bounds(contract):
    """Extract constant upper bounds `(name, off, sz, bd)` on input buffer elements/views from `asks`."""
    ebs = contract.get("elem_bytes") or {}
    views = {".u16": 2, ".u32": 4, ".u64": 8}
    out = []

    def walk(cond):
        if not isinstance(cond, tuple) or len(cond) != 4 or cond[0] != "bin":
            return
        _, op, a, b = cond
        if op == "&&":
            walk(a)
            walk(b)
            return
        if op in ("<", "<=") and isinstance(b, tuple) and len(b) == 2 and b[0] == "num":
            bd = int(b[1]) + int(op == "<=")
            if bd <= 0:
                return
            if (isinstance(a, tuple) and len(a) == 3 and a[0] == "index"
                    and a[1][:1] == ("name",) and a[2][:1] == ("num",)):
                nm, idx = a[1][1], int(a[2][1])
                eb = ebs.get(nm, 1)
                if idx >= 0 and eb in (1, 2, 4, 8):
                    out.append((nm, idx * eb, eb, bd))
            elif (isinstance(a, tuple) and len(a) == 3 and a[0] == "call" and a[1] in views
                    and len(a[2]) == 2 and a[2][0][:1] == ("name",) and a[2][1][:1] == ("num",)):
                nm, off = a[2][0][1], int(a[2][1][1])
                if off >= 0:
                    out.append((nm, off, views[a[1]], bd))

    for cond in contract.get("asks") or ():
        walk(cond)
    return out


_B64_ALPHA = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"


def _extract_num_bounds(contract):
    """Collect constant bounds, spans of the form offset + width <= length, and pairs of names that are equal."""
    lo, hi, spans, equal = {}, {}, [], []

    def bound(a, b, gap):
        # a + gap <= b. For integer arguments a < b has gap one.
        if a[0] == 'name' and b[0] == 'num':
            v = int(b[1]) - gap
            hi[a[1]] = min(hi.get(a[1], v), v)
        elif a[0] == 'num' and b[0] == 'name':
            v = int(a[1]) + gap
            lo[b[1]] = max(lo.get(b[1], v), v)
        elif b[0] == 'name':
            if a[:2] == ('bin', '+'):
                a, width = a[2:]
                if a[0] == 'num':
                    a, width = width, a
                if width[0] != 'num':
                    return
                gap += int(width[1])
            if a[0] == 'name':
                spans.append((a[1], gap, b[1]))

    def walk(cond):
        if not isinstance(cond, tuple) or len(cond) != 4 or cond[0] != 'bin':
            return
        _, op, a, b = cond
        if op == '&&':
            walk(a)
            walk(b)
        if op == '==' and a[0] == b[0] == 'name':
            equal.append((a[1], b[1]))
            return
        if op in ('<=', '<', '=='):
            bound(a, b, int(op == '<'))
        if op in ('>=', '>', '=='):
            bound(b, a, int(op == '>'))

    for cond in contract.get('asks') or ():
        walk(cond)
    return lo, hi, spans, equal


def _spec_byte_constants_from_spec(spec, spec_text=""):
    """Byte constants (0..255) named in a parsed specification, in first-written order."""
    vals = []
    seen = set()

    def add(v):
        if isinstance(v, int) and 0 <= v <= 255 and v not in seen:
            seen.add(v)
            vals.append(v)

    sources = list((spec.fns or {}).values()) + list((spec.consts or {}).values())

    def walk(x):
        if isinstance(x, tuple):
            if len(x) == 2 and x[0] == "num":
                add(x[1])
            for y in x:
                walk(y)
        elif isinstance(x, list):
            for y in x:
                walk(y)
        elif isinstance(x, dict):
            for y in x.values():
                walk(y)

    for src in sources:
        walk(src)
    if not vals:
        for tok in re.findall(r"\b(\d{1,3})\b", spec_text or ""):
            add(int(tok))
    return vals


def _make_cases(contract, n_cases=16, seed=1, byte_consts=()):
    """Generate edge-case and random concrete inputs for a contract's arguments."""
    args = contract.get("args", ())
    kinds = [(name, _parse_arg_kind(ptype)) for name, ptype in args]
    if any(k[0] == "unsupported" for _, k in kinds):
        return None, kinds

    leaves = contract.get("leaves", ()) or ()
    out_names = {lv["name"] for lv in leaves}
    inout_names = {
        lv["name"] for lv in leaves
        if any(_expr_mentions(lv2.get("expr"), lv["name"]) for lv2 in leaves)
        or _expr_mentions(contract.get("returns"), lv["name"])
    }
    len_vars = {k[1] for _, k in kinds if k[0] == "bytes" and isinstance(k[1], str)}
    lo_b, hi_b, spans, equal = _extract_num_bounds(contract)
    num_align = {}
    for aname, al in (contract.get("aligns") or ()):
        if al > num_align.get(aname, 1):
            num_align[aname] = al
    rng = random.Random(seed)

    # Structured edge patterns first (catches off-by-one, empty, zero/nonzero, equal/differing, Base64/IPv4)
    edge_lens = [0, 1, 2, 3, 4, 8, 16, 20, 32, 64]
    patterns = [
        "b64_valid", "b64_bad_last", "ipv4_ok", "zero", "first_nz",
        "last_nz", "all_ff", "ramp", "same_a", "diff_first", "diff_last",
    ]
    if byte_consts:
        trio = [f"spec_trio:{v}" for v in byte_consts if v >= 2][:6]
        patterns = trio + ["spec_cycle"] + patterns
    if sum(k[0] == "bytes" and (name not in out_names or name in inout_names) for name, k in kinds) > 1:
        both = ["zero", "same_a", "diff_first", "diff_last"]        # (of two arrays first whether they are the same, and then of lengths 1 to 3)
        patterns = both + [p for p in patterns if p not in both]
    pure_scalar = (
        not any(kk[0] == "bytes" for _, kk in kinds)
        and contract.get("decreases") is None
    )
    num_idx = {nm: idx for idx, (nm, kk) in enumerate(kinds) if kk[0] == "number"}
    n_num = len(num_idx)
    cases = []

    for ci in range(n_cases):
        env = {}
        caps = {}
        pat_pre = patterns[ci] if ci < len(patterns) else "rand"
        is_spec_trio = pat_pre.startswith("spec_trio:")
        # 1. Assign numbers, 32-bit words, and 64-bit counters (respecting `requires` bounds and alignments)
        for name, k in kinds:
            if k[0] == "number":
                al = num_align.get(name, 1)
                l = lo_b.get(name, 0)
                if al > 1 and l % al != 0:
                    l = ((l + al - 1) // al) * al
                h = hi_b.get(name, max(l, (48 if name in len_vars else max(1000, al * 4))))
                if h < l:
                    h = l
                cap_h = min(h, l + max(64 if name in len_vars else 1000, al * 4))
                if al > 1:
                    cap_h = (cap_h // al) * al
                    if cap_h < l:
                        cap_h = l
                caps[name] = l, cap_h, al
                if l == h or l == cap_h:
                    env[name] = l
                elif al > 1:
                    q_lo, q_hi = l // al, cap_h // al
                    q_cands = [q for q in [q_lo, q_lo + 1, 0, 1, 2, q_hi] if q_lo <= q <= q_hi]
                    q = q_cands[ci] if ci < len(q_cands) else rng.randint(q_lo, q_hi)
                    env[name] = q * al
                elif name in len_vars:
                    if is_spec_trio:
                        env[name] = min(cap_h, max(l, 3))
                    else:
                        cands = [v for v in edge_lens if l <= v <= cap_h]
                        if l not in cands:
                            cands.insert(0, l)
                        if cap_h not in cands:
                            cands.append(cap_h)
                        env[name] = cands[ci] if ci < len(cands) else rng.randint(l, cap_h)
                else:
                    cands = [v for v in [l, l + 1, 0, 1, 2, 7, 16, 64, cap_h] if l <= v <= cap_h]
                    if pure_scalar:
                        p_i = num_idx[name]
                        hi_cands = [v for v in [l, l + 1, 0, 1, 32767, 32768, 65535, h // 2, h - 1, h] if l <= v <= h]
                        # Deterministic small-value prefix (0..4), then deterministic per-param max x small/mid
                        # mixes (5..10) so 16-case prefilter always hits (hi, 1) / (hi, 32767) / (l, hi) / (hi, hi),
                        # followed by random boundary mixes and general random draws.
                        if ci < 5 and ci < len(cands):
                            env[name] = cands[ci]
                        elif ci == 5:
                            env[name] = h if (n_num == 1 or p_i == 0) else l
                        elif ci == 6:
                            env[name] = h if (n_num == 1 or p_i == 0) else (l + 1 if l + 1 <= h else l)
                        elif ci == 7:
                            env[name] = h if (n_num == 1 or p_i == 0) else (32767 if l <= 32767 <= h else h // 2)
                        elif ci == 8:
                            env[name] = h if (n_num == 1 or p_i == (n_num - 1)) else l
                        elif ci == 9:
                            env[name] = h
                        elif ci == 10:
                            env[name] = (h - 1) if h > l else h
                        elif ci < 20 and hi_cands:
                            env[name] = rng.choice(hi_cands)
                        else:
                            env[name] = rng.randint(l, cap_h)
                    else:
                        p_i = num_idx[name]
                        env[name] = cands[(ci + (p_i if ci else 0)) % len(cands)] if ci < len(cands) else rng.randint(l, cap_h)

        # Sample a position and its slice together, within the same size
        # range. The interpreter still tests every requires clause.
        for si, (start, width, length) in enumerate(spans):
            if length not in len_vars or start not in caps or start in len_vars:
                continue
            low, _, stride = caps[start]
            _, high, unit = caps[length]
            length_min = (low + width + unit-1) // unit * unit
            if length_min <= high:
                env[length] = max(env[length], length_min)
                last = (env[length] - width) // stride * stride
                if env[start] > last:
                    steps = (last - low) // stride + 1
                    env[start] = low + (rng.randrange(steps) if ci >= 9 else ((ci + si) % steps)) * stride
        for one, other in equal:
            if one in env and other in env:
                env[other] = env[one]

        # 2. Assign the bytes of the arrays
        pat = pat_pre
        prev_bytes = None
        for name, k in kinds:
            if k[0] == "bytes":
                ln = k[2] * (k[1] if isinstance(k[1], int) else env[k[1]])
                if name in out_names and name not in inout_names:
                    bs = [0xAA] * ln
                elif pat == "b64_valid":
                    bs = [_B64_ALPHA[i % 64] for i in range(ln)]
                elif pat == "b64_bad_last":
                    bs = [_B64_ALPHA[i % 64] for i in range(ln)]
                    if ln > 0: bs[-1] = ord("!")
                elif pat == "ipv4_ok" and ln >= 20:
                    # Minimal valid 20-byte IPv4 header (version=4, ihl=5, totlen=20, valid checksum)
                    hdr = [0x45, 0x00, 0x00, 0x14, 0x00, 0x00, 0x00, 0x00, 0x40, 0x06, 0x7A, 0xE5,
                           0x7F, 0x00, 0x00, 0x01, 0x7F, 0x00, 0x00, 0x01]
                    s = sum((hdr[2 * j] << 8) + hdr[2 * j + 1] for j in range(10) if j != 5)
                    while s >> 16:
                        s = (s & 0xFFFF) + (s >> 16)
                    cs = (~s) & 0xFFFF
                    hdr[10], hdr[11] = cs >> 8, cs & 0xFF
                    bs = hdr + [0] * (ln - 20)
                elif pat.startswith("spec_trio:"):
                    c = int(pat.split(":", 1)[1])
                    bs = [(c + i) & 0xFF for i in range(ln)]
                    if ln >= 3:
                        bs[0], bs[1], bs[2] = 0, c, 1
                    elif ln == 2:
                        bs[0], bs[1] = 0, c
                    elif ln == 1:
                        bs[0] = c
                elif pat == "spec_cycle" and byte_consts:
                    bs = [byte_consts[(i + ci) % len(byte_consts)] for i in range(ln)]
                elif pat == "zero":
                    bs = [0] * ln
                elif pat == "first_nz":
                    bs = [0] * ln
                    if ln > 0: bs[0] = 1
                elif pat == "last_nz":
                    bs = [0] * ln
                    if ln > 0: bs[-1] = 1
                elif pat == "all_ff":
                    bs = [0xFF] * ln
                elif pat == "ramp":
                    bs = [(i * 17 + 1) & 0xFF for i in range(ln)]
                elif pat == "same_a" and prev_bytes is not None and len(prev_bytes) == ln:
                    bs = list(prev_bytes)
                elif pat == "diff_first" and prev_bytes is not None and len(prev_bytes) == ln:
                    bs = list(prev_bytes)
                    if ln > 0: bs[0] ^= 1
                elif pat == "diff_last" and prev_bytes is not None and len(prev_bytes) == ln:
                    bs = list(prev_bytes)
                    if ln > 0: bs[-1] ^= 1
                else:
                    bs = [rng.randint(0, 255) for _ in range(ln)]
                for rb_nm, rb_off, rb_sz, rb_bd in _extract_buf_bounds(contract):
                    if rb_nm == name and rb_bd > 0 and rb_off + rb_sz <= ln:
                        cur_v = sum(bs[rb_off + j] << (8 * j) for j in range(rb_sz))
                        if cur_v >= rb_bd:
                            clamped = (rb_bd - 1) if pat == "all_ff" else (cur_v % rb_bd)
                            for j in range(rb_sz):
                                bs[rb_off + j] = (clamped >> (8 * j)) & 0xFF
                env[name] = bs
                if name not in out_names and prev_bytes is None:
                    prev_bytes = bs
        cases.append(env)
    return cases, kinds


def _fmt_env(env, kinds, widths, common):
    """The arguments of a run, an array by the first numbers in it (`widths`: how many bytes each has), and by where it begins if it has bytes in `common` with another."""
    parts = []
    for name, k in kinds:
        v = env[name]
        if k[0] == "number":
            parts.append(f"{name}={v}")
        else:
            wide = widths.get(name, 1)
            first = 8 if wide == 1 else 16
            shown = [str(b) if wide == 1 else f"0x{b:0{2 * wide}x}" for b in _numbers(v[:first], wide)]
            where = "=%s%s" % (common[name][0], "%+d" % common[name][1] if common[name][1] else "") if name in common else ""
            parts.append(f"{name}{where}=[{', '.join(shown)}{', ...' if len(v) > first else ''}]")
    return ", ".join(parts)


APART = 1 << 20  # the arguments of a run are laid at least this far apart: an access just outside one is near no other


def _after(addr, nbytes, gran):
    """Where the argument after one of `nbytes` at `addr` is laid: on the granule, APART or more past its end."""
    step = max(gran, APART)
    return (addr + nbytes + APART + step - 1) // step * step


def _laid(contract, env, kinds, widths, turn):
    """Where the arrays of a run lie, {name: (address, how many bytes)}, what is there, and the arguments with that: two arrays that have bytes in common hold the same in them.
    `common`: {the one that is only read: (the other one, how many elements after it the first begins)}. Two that may have bytes in common take `turn`s with and without."""
    aligned = dict(contract.get("aligns") or ())
    gran = max(64, *aligned.values(), *(g for _, g in contract.get("disjoint") or ()), 0)
    at, free, common = {}, ((0x100000 + gran - 1) // gran) * gran, {}
    for name, k in kinds:
        if k[0] != "number": at[name] = free; free = _after(free, len(env[name]), gran)
    for how, w, r in contract.get("shared") or ():
        turn, way = divmod(turn, 2 if how == "same_or_disjoint" else 4); by = (None, 0, -1, 1)[way]
        if by is None or how == "same_or_disjoint" and len(env[w]) != len(env[r]): continue
        step = max(widths.get(w, 1), aligned.get(w, 1), aligned.get(r, 1)); at[r] = at[w] + by * step; common[r] = w, by * step // widths.get(w, 1)
    there = {at[name] + i: b & 0xFF for name in at for i, b in enumerate(env[name])}
    return {name: (a, len(env[name])) for name, a in at.items()}, there, {**env, **{name: [there[at[name] + i] for i in range(len(env[name]))] for x in common for name in (x, common[x][0])}}, common


def _outside(tr, buf_info, target, line_maps):
    """The first read or write of a run that is inside no argument and not in the frame in use (from the
    stack pointer up to where it was when the function was entered; on x86-64 the return address is
    above that): (what to say of it, the access in short), or None. A prefetch reads nothing."""
    top = tr["sp_entry"] - (8 if target == "x86_64" else 0)
    for a in tr["accesses"]:
        lo, hi, size = a["addr"], a["addr"] + a["size"], a["size"]
        # The caller supplies the return address. Only RET itself may
        # consume that slot; a load at the same address is still a fault.
        if target == 'x86_64' and a.get('return_slot') and (a['kind'], lo, size) == ('R', top, 8):
            continue
        if a["kind"] == "P" or a["sp"] <= lo and hi <= top or any(at <= lo and hi <= at + n for at, n in buf_info.values()):
            continue
        near = [(name, at, n) for name, (at, n) in buf_info.items() if at - APART // 2 <= lo < at + n + APART // 2]
        if near:
            name, at, n = near[0]
            short = f"at `{name}` {'-' if lo < at else '+'} {abs(lo - at)}"
            where = f"{short}, which is not inside `{name}` ({n} bytes)"
        elif top - APART <= lo < top + APART:
            short = "on the stack"
            parts = ((min(size, a["sp"] - lo), "below the stack pointer"), (min(size, hi - top), "above the frame in use"))
            where = "on the stack, " + " and ".join(f"{n} of them {what}" for n, what in parts if n > 0)
        else:
            short = f"at address {lo:#x}"
            where = f"{short}, which is in no argument and not on the stack"
        rows = (line_maps or {}).get(a['fn']) or ()
        at = next((r for r in rows if r['pc'] == a['pc']), None)
        src = f"`{a['fn']}`+{a['pc']:#x}"
        if at:
            file = os.path.basename(at.get('file', ''))
            source = (at.get('hl_src') or at['asm']).strip()
            src = (f'{file}, ' if file else '') + f"line {at['line']} (`{source}`)"
        verb, done = ("reads", "read") if a["kind"] == "R" else ("writes", "written")
        nbytes = f"{size} byte{'' if size == 1 else 's'}"
        return f"{src} {verb} {nbytes} {where}", f"{nbytes} {done} {short}"
    return None


def _param_regs(contract, kinds, target):
    """The register each argument is passed in: the one the contract's own `calling` gives it, else
    the C ABI's for its place; None where an argument has neither."""
    in_map = (contract.get("calling") or {}).get("in") or {}
    abi = ARG_REGS_ARM if target == "arm64" else ARG_REGS_X86
    regs = [in_map.get(name) or (abi[idx] if idx < len(abi) else None) for idx, (name, _) in enumerate(kinds)]
    return None if None in regs else regs


def refute_function(programs, symbol, spec_text, target, cases=16, seed=1, max_steps=50000, line_maps=None, spec_fuel=None):
    """Run concrete probe inputs on `symbol` through core/conc.py and compare against `spec_text`.
    Returns dict with status in {'FALSE', 'not refuted', 'skipped'}; with 'FALSE' also `numbers`, the
    numbers among the arguments of the probe it was found on. A run is judged first by each read and
    write (inside an argument or the frame in use), then by what it leaves behind. `line_maps`, where
    given, lets an access be said by its source line and statement."""
    probes = []
    if spec_fuel is None:
        spec_fuel = _default_spec_fuel()
    res = _refute(programs, symbol, spec_text, target, cases, seed, max_steps, probes, line_maps, spec_fuel)
    if res["status"] == "FALSE":
        res["numbers"] = probes[-1]
    return res


# Decoders emit `.call name`, `.bl name` and named tail branches. A local
# jump has a numeric target. Even a name like `x0` can denote a function.
_CALL_RE = re.compile(r"^\s*\.?(?:call|bl|jmp|b)\s+([A-Za-z_][A-Za-z0-9_.$]*)\s*$")


def _missing_callees(programs, symbol):
    """Return sorted external call/tail-call target names reachable from `symbol` that are absent from `programs`."""
    seen = set()
    queue = [symbol]
    missing = set()
    while queue:
        cur = queue.pop()
        if cur in seen:
            continue
        seen.add(cur)
        decoded = programs.get(cur)
        if not decoded:
            missing.add(cur)
            continue
        for item in decoded:
            text = item[2] if len(item) >= 3 else ""
            m = _CALL_RE.match(str(text))
            if not m:
                continue
            tgt = m.group(1)
            if tgt in programs:
                if tgt not in seen:
                    queue.append(tgt)
            else:
                missing.add(tgt)
    return sorted(missing)


def _refute(programs, symbol, spec_text, target, cases, seed, max_steps, probes, line_maps, spec_fuel):
    spec, bconsts = _get_spec_cached(spec_text)
    if symbol not in spec.contracts:
        return {"status": "skipped", "reason": f"no contract for {symbol}", "cases_run": 0}
    missing = _missing_callees(programs, symbol)
    if missing:
        shown = ", ".join(missing[:4]) + (f" (+{len(missing) - 4} more)" if len(missing) > 4 else "")
        # A function that is called by its contract is not there to be run.
        more = "" if all(m.startswith("accord_") for m in missing) else " (use full-file `check` to probe across calls)"
        return {
            "status": "skipped",
            "reason": f"callee(s) absent from compiled function set: {shown}{more}",
            "cases_run": 0,
        }
    contract = spec.contracts[symbol]
    # An instruction reads or writes at most 64 bytes, so a run cannot go through arrays that are longer than this.
    held = sum(k[1] for k in (_parse_arg_kind(ptype) for _, ptype in contract.get("args", ())) if k[0] == "bytes" and isinstance(k[1], int))
    if held > 64 * max_steps:
        return {"status": "skipped", "reason": f"its arrays hold {held} bytes, more than a run of {max_steps} steps can go through", "cases_run": 0}
    # Only handle simple unconditional returns / whole-output leaves cleanly
    leaves = contract.get("leaves", ()) or ()

    widths = contract.get("elem_bytes", {})
    generated, kinds = _make_cases(contract, n_cases=cases, seed=seed, byte_consts=bconsts)
    if generated is None:
        return {"status": "skipped", "reason": "contract argument kind not supported by quick refuter", "cases_run": 0}

    calling = contract.get("calling") or {}
    param_regs = _param_regs(contract, kinds, target)
    if param_regs is None:
        return {"status": "skipped", "reason": "custom calling convention exceeds C-ABI arg registers", "cases_run": 0}
    callee_saved = (
        tuple(calling["preserves"])
        if calling.get("preserves") is not None
        else (CALLEE_SAVED_ARM if target == "arm64" else CALLEE_SAVED_X86)
    )
    ret_reg = calling.get("out") or ("x0" if target == "arm64" else "rax")
    sp_name = "sp" if target == "arm64" else "rsp"
    out_names = {lv["name"] for lv in leaves}
    stack_lim = contract.get("stack") or 0
    N = ode.Numbers()
    ran = 0
    spec.deep = 0
    spec.fn_cache.clear()
    spec.fuel = spec_fuel

    try:
      for env in generated:
        buf_info, init_mem, env, common = _laid(contract, env, kinds, widths, ran)
        given = _fmt_env(env, kinds, widths, common)
        try:
            req_ok = _eval_requires(spec, contract, env)
        except ode.FuelExhausted:
            return {"status": "skipped", "reason": "spec evaluation reached deterministic step budget", "cases_run": ran}
        if not req_ok:
            continue
        ran += 1
        probes.append({name: env[name] for name, k in kinds if k[0] == "number"})
        init_regs = {}
        for ci, r in enumerate(callee_saved):
            init_regs[r] = 0x5500000000000000 + ci * 0x10101
        sp_entry = 0x70000000
        init_regs[sp_name] = sp_entry

        for reg, (name, k) in zip(param_regs, kinds): init_regs[reg] = env[name] if k[0] == "number" else buf_info[name][0]

        tr = estimate.trace_memory(programs, symbol, target, init_regs=init_regs, init_mem=init_mem, max_steps=max_steps)

        # 0. Every read and write is inside an argument or the frame in use
        out = _outside(tr, buf_info, target, line_maps)
        if out is not None:
            return {
                "status": "FALSE", "cases_run": ran, "input": given, "reason": out[0],
                "expected": "every read and write inside one argument or the frame in use", "actual": out[1],
            }

        # 1. Fault or step cap
        if not tr["returned"] or tr["fault"] is not None:
            flt = str(tr["fault"] or "did not return")
            if flt.startswith("hit max_steps"):
                return {
                    "status": "inconclusive", "cases_run": ran, "input": given,
                    "reason": f"concrete probe reached interpreter step limit ({flt}); not a proof of non-termination (check loop exit condition and byte-vs-word strides)",
                }
            return {
                "status": "FALSE", "cases_run": ran, "input": given,
                "reason": f"fault during concrete execution: {flt}",
                "expected": "returns cleanly", "actual": flt,
            }

        # 2. Stack pointer and callee-saved registers
        if tr["final_regs"].get(sp_name) != sp_entry:
            return {
                "status": "FALSE", "cases_run": ran, "input": given,
                "reason": f"stack pointer {sp_name} changed on return",
                "expected": hex(sp_entry), "actual": hex(tr["final_regs"].get(sp_name, 0)),
            }
        for r in callee_saved:
            if tr["final_regs"].get(r) != init_regs[r]:
                return {
                    "status": "FALSE", "cases_run": ran, "input": given,
                    "reason": f"callee-saved register {r} changed on return",
                    "expected": hex(init_regs[r]), "actual": hex(tr["final_regs"].get(r, 0)),
                }

        # 3. Check return value (`returns EXPR`)
        if contract.get("returns") is not None:
            try:
                want = _to_int(spec.eval(N, contract["returns"], env))
            except ode.FuelExhausted:
                return {"status": "skipped", "reason": "spec evaluation reached deterministic step budget", "cases_run": ran}
            except Exception as exc:
                return {"status": "skipped", "reason": f"spec eval failed: {exc}", "cases_run": ran}
            got = tr["final_regs"].get(ret_reg, 0)
            if got != want:
                return {
                    "status": "FALSE", "cases_run": ran, "input": given,
                    "reason": f"return value in {ret_reg} disagrees with contract",
                    "expected": str(want), "actual": str(got),
                }
            lo, hi = contract.get("ret_from", 0), contract.get("ret_below")
            if got < lo or (hi is not None and got >= hi):
                bound = f">= {lo}" if got < lo else f"< {hi}"
                return {
                    "status": "FALSE", "cases_run": ran, "input": given,
                    "reason": f"return value in {ret_reg} violates contract bound `result {bound}`",
                    "expected": bound, "actual": str(got),
                }

        # 4. Check output buffers (`ensures OUT = EXPR`)
        fmem = tr["final_mem"]
        for lv in leaves:
            oname = lv["name"]
            if oname not in buf_info:
                continue
            addr, blen = buf_info[oname]
            try:
                want_val = spec.eval(N, lv["expr"], env)
            except ode.FuelExhausted:
                return {"status": "skipped", "reason": "spec evaluation reached deterministic step budget", "cases_run": ran}
            except Exception as exc:
                return {"status": "skipped", "reason": f"spec eval failed: {exc}", "cases_run": ran}
            want_list = _to_int_list(want_val)
            first, end = (_to_int(spec.eval(N, bound, env)) for bound in lv["part"]) if lv.get("part") else (0, blen)      # (a promise may be about a part of an array)
            got_list = [fmem.get(addr + i, 0) for i in range(first, end)]
            wide = widths.get(oname, 1)
            unit = {1: "bytes", 4: "words"}.get(wide, "elements")
            what = oname + (f"[{first // wide}..{end // wide}]" if lv.get("part") else "")
            if len(got_list) != len(want_list):
                return {
                    "status": "FALSE", "cases_run": ran, "input": given,
                    "reason": f"`{what}` has {len(got_list) // wide} {unit}, and the contract gives {len(want_list) // wide}",
                    "expected": str(len(want_list) // wide), "actual": str(len(got_list) // wide),
                }
            if got_list != want_list and wide > 1:
                w_got, w_want, at = _numbers(got_list, wide), _numbers(want_list, wide), first // wide
                bad_ws = [j for j, w in enumerate(w_want) if w_got[j] != w]
                wi = bad_ws[0]
                of = f" of `{what}`" if lv.get("part") else ""
                return {
                    "status": "FALSE", "cases_run": ran, "input": given,
                    "reason": f"output `{oname}[{at + wi}]` disagrees with contract ({len(bad_ws)}/{len(w_want)} {unit}{of} differ)",
                    "expected": f"{oname}[{at + wi}]=0x{w_want[wi]:0{2 * wide}x}", "actual": f"{oname}[{at + wi}]=0x{w_got[wi]:0{2 * wide}x}",
                    "detail": "\n".join(_diagnose_word_mismatch(w_want, w_got)) if wide == 4 else "",
                }
            if got_list != want_list:
                i = next(i for i, (g, w) in enumerate(zip(got_list, want_list)) if g != w)
                return {
                    "status": "FALSE", "cases_run": ran, "input": given,
                    "reason": f"output `{oname}[{first + i}]` disagrees with contract",
                    "expected": str(want_list[i]), "actual": str(got_list[i]),
                }

        # What is promised beside equations: of the result, of what was given, and of numbers in what is written.
        said = {**env, "result": tr["final_regs"].get(ret_reg, 0)}
        for x, run, off, size in contract.get("places") or ():
            said[x] = sum(fmem.get(buf_info[run][0] + off + j, 0) << (8 * j) for j in range(size))
        try:
            false = next((e for e in contract.get("post_facts") or () if not _asserted(spec, N, e, said)), None)
        except ode.FuelExhausted:
            return {"status": "skipped", "reason": "spec evaluation reached deterministic step budget", "cases_run": ran}
        if false is not None:
            wide = {x: f"{run}[{off // size}]" if widths.get(run, 1) == size else f"{run}.u{8 * size}({off})" for x, run, off, size in contract.get("places") or ()}
            found = ", ".join(f"{wide.get(x, x)} = {said[x]}" for x in dict.fromkeys(_names(false)) if isinstance(said.get(x), int))
            return {
                "status": "FALSE", "cases_run": ran, "input": given,
                "reason": f"a promise of the contract is not so: `{_shown(false, wide)}`", "expected": _shown(false, wide), "actual": found,
            }

        # 5. Check no read-only input buffer was overwritten, where it is no part of one that is written
        written = {a + i for name, (a, n) in buf_info.items() if name in out_names for i in range(n)} if common else ()
        for name, (addr, blen) in buf_info.items():
            if name in out_names:
                continue
            for i in range(blen):
                if fmem.get(addr + i, 0) != init_mem.get(addr + i, 0) and addr + i not in written:
                    return {
                        "status": "FALSE", "cases_run": ran, "input": given,
                        "reason": f"read-only input `{name}` modified at byte +{i}",
                        "expected": str(init_mem.get(addr + i, 0)), "actual": str(fmem.get(addr + i, 0)),
                    }

      return {"status": "not refuted", "cases_run": ran}
    finally:
        spec.fuel = None


def _asserted(spec, N, e, env):
    """Is this assertion so? A comparison of what has no value is not. (`Contract.Asserts`)"""
    if e[0] == "bin" and e[1] in ("&&", "||"):
        return (all if e[1] == "&&" else any)(_asserted(spec, N, x, env) for x in e[2:])
    try:
        return bool(spec.eval(N, e, env))
    except ode.FuelExhausted:
        raise
    except Exception:
        return False


def _names(e):
    """The names in an expression, from left to right."""
    if isinstance(e, (tuple, list)):
        return [e[1]] if e[:1] == ("name",) else [x for part in e for x in _names(part)]
    return []


def _shown(e, places):
    """An expression as its reader would write it."""
    kind, *parts = e if isinstance(e, (tuple, list)) else (None,)
    shown = lambda e: _shown(e, places)
    if kind == "num": return str(parts[0])
    if kind == "name": return places.get(parts[0], parts[0])
    if kind == "bin": return f"{shown(parts[1])} {parts[0]} {shown(parts[2])}"
    if kind == "index": return f"{shown(parts[0])}[{shown(parts[1])}]"
    if kind == "call":
        f, args = parts
        return f"{shown(args[0])}{f}({shown(args[1])})" if f.startswith(".") else f"{f}({', '.join(map(shown, args))})"
    if kind == "ifx": return f"if {shown(parts[0])} {{ {shown(parts[1])} }} else {{ {shown(parts[2])} }}"
    return str(e)


def _diagnose_word_mismatch(w_want, w_got):
    """Build a concise lane-by-lane word comparison plus layout/transpose/permutation diagnosis."""
    nw = len(w_want)
    lines = []
    # 1. Detect exact transpose / lane-interleaving / permutation patterns
    layout_note = None
    if nw == 16 and all(w_got[4 * r + c] == w_want[4 * c + r] for r in range(4) for c in range(4)):
        layout_note = "output words are a 4x4 transpose of expected (`got[4*r+c] == want[4*c+r]`) — check transpose order"
    elif nw == 32 and all(w_got[4 * w + l] == w_want[8 * l + w] for l in range(4) for w in range(8)):
        layout_note = "output words are lane-interleaved (`got[4*w+lane] == want[8*lane+w]`) — missing or inverted 4x4 output transpose"
    elif nw == 32 and all(w_got[8 * l + w] == w_want[4 * w + l] for l in range(4) for w in range(8)):
        layout_note = "output words are transposed across the 4 blocks (`got[8*lane+w] == want[4*w+lane]`) — check transpose order"
    elif nw == 64 and all(w_got[4 * w + l] == w_want[16 * l + w] for l in range(4) for w in range(16)):
        layout_note = "output words are lane-interleaved (`got[4*w+lane] == want[16*lane+w]`) — missing or inverted 4x4 output transpose"
    elif nw == 64 and all(w_got[16 * b + 4 * r + c] == w_want[16 * b + 4 * c + r] for b in range(4) for r in range(4) for c in range(4)):
        layout_note = "each 16-word block is 4x4 transposed (`got[16*b+4*r+c] == want[16*b+4*c+r]`) — check block transpose order"
    elif sorted(w_got) == sorted(w_want):
        # Build non-identity word mapping
        used = set()
        maps = []
        for i, gv in enumerate(w_got):
            for j, wv in enumerate(w_want):
                if j not in used and wv == gv:
                    used.add(j)
                    if i != j:
                        maps.append(f"got[{i}]==want[{j}]")
                    break
        layout_note = "output words are a permutation of expected words: " + ", ".join(maps[:8]) + (" ..." if len(maps) > 8 else "")
    elif nw >= 8 and len(set(w_got)) < len(set(w_want)):
        seen_w = {}
        dups = []
        for i, gv in enumerate(w_got):
            if gv in seen_w:
                dups.append(f"w[{seen_w[gv]}]==w[{i}]=0x{gv:08x}")
            else:
                seen_w[gv] = i
        if dups:
            layout_note = "duplicate output words (" + ", ".join(dups[:3]) + ") — check overwritten vector lane or repeated gather/schedule index"
    if layout_note:
        lines.append(f"  layout:   {layout_note}")
    # 2. Per-block summary for 4-way outputs (32 words = 4x8, 64 words = 4x16)
    if nw in (32, 64):
        bsz = nw // 4
        bparts = []
        for b in range(4):
            ok_b = sum(1 for k in range(bsz) if w_got[b * bsz + k] == w_want[b * bsz + k])
            bparts.append(f"blk{b}:{ok_b}/{bsz}")
        lines.append(f"  blocks:   {', '.join(bparts)}")
    # 3. Lane-by-lane hex view of the first 2 differing 4-word vectors
    shown_vecs = 0
    for v_idx in range((nw + 3) // 4):
        lo = v_idx * 4
        hi = min(nw, lo + 4)
        if any(w_got[k] != w_want[k] for k in range(lo, hi)):
            w_s = " ".join(f"{w_want[k]:08x}" for k in range(lo, hi))
            g_s = " ".join(f"{w_got[k]:08x}" for k in range(lo, hi))
            m_s = " ".join("   OK   " if w_got[k] == w_want[k] else "  DIFF  " for k in range(lo, hi))
            lines.append(f"  words[{lo:2d}..{hi-1:2d}] want: [{w_s}]")
            lines.append(f"  words[{lo:2d}..{hi-1:2d}] got:  [{g_s}]")
            lines.append(f"               diff: [{m_s}]")
            shown_vecs += 1
            if shown_vecs >= 2:
                break
    return lines


def _tag_word_name(val, tag_names):
    """Format a 32-bit word as its symbolic input tag `arg[w]` if unchanged, else 8-hex."""
    if val in tag_names:
        return tag_names[val]
    return f"0x{val:08x}"


def lane_trace(programs, symbol, spec_text, target, line_maps, numbers=None, max_events=48, max_steps=50000):
    """Where the words of the arguments go, as lines of text: none where no vector register gets one,
    and None where no run can be made (for the reasons `refute_function` gives for `skipped`).

    The function is run once through `core/conc.py` on arguments whose every 32-bit word is a number
    that names it (`blocks[3]`). Each instruction, of the function or of one it calls, that leaves such
    a word in a vector register it wrote gives a line: the source line, the statement or instruction,
    the register and its lanes. The rule names no instruction, so no row of a table can be missing.
    `line_maps` gives, for each function of `programs`, the source line of each instruction.
    `numbers` gives the numbers among the arguments (those of the probe a counterexample was found
    on); without it each is the least its `requires` gives, or 64."""
    spec = ode.Spec(spec_text)
    if symbol not in spec.contracts:
        return None
    contract = spec.contracts[symbol]
    args = contract.get("args", ())
    kinds = [(name, _parse_arg_kind(ptype)) for name, ptype in args]
    regs = _param_regs(contract, kinds, target)
    if regs is None or any(k[0] == "unsupported" for _, k in kinds):
        return None
    lo_b, *_ = _extract_num_bounds(contract)

    def number(name):
        return (numbers or {}).get(name, lo_b.get(name, 64))

    init_regs = {}
    init_mem = {}
    tag_names = {}
    cur_addr = 0x100000
    for idx, (name, k) in enumerate(kinds):
        reg = regs[idx]
        if k[0] == "number":
            init_regs[reg] = number(name)
        else:
            nbytes = k[2] * (k[1] if isinstance(k[1], int) else number(k[1]))
            init_regs[reg] = cur_addr
            for w in range(nbytes // 4):
                tval = ((0xA0 + idx) << 24) | w
                tag_names[tval] = f"{name}[{w}]"
                raw = struct.pack("<I", tval)
                for b in range(4):
                    init_mem[cur_addr + 4 * w + b] = raw[b]
            cur_addr = _after(cur_addr, nbytes, 64)

    source = {sym: {at["pc"]: at for at in lmap} for sym, lmap in line_maps.items()}
    events = []
    before = [{i: (0,) * 16 for i in range(32)}]

    def on_step(sym, pc, row, st):
        wide = "zmm" in row.asm  # the instruction names a 512-bit register: sixteen lanes, not four
        for i in range(32):
            lanes = st.x[i][:16 if wide else 4]
            if lanes != before[0][i][:len(lanes)] and any(w in tag_names for w in lanes):
                at = source[sym][pc]
                reg = "zmm" if wide else ("v" if target == "arm64" else "xmm")
                events.append(f"  line {at['line']:4d} | {(at.get('hl_src') or at['asm']).strip():<42s} -> {reg}{i} = "
                              f"[{', '.join(_tag_word_name(w, tag_names) for w in lanes)}]")
        before[0] = dict(st.x)

    tr = estimate.trace_memory(programs, symbol, target, init_regs=init_regs, init_mem=init_mem, max_steps=max_steps, on_step=on_step)
    if not events:
        return []
    out = _lane_events_output(events, symbol, target, max_events=max_events)
    if tr["fault"] is not None:
        out.append(f"  ... (the run did not reach its end: {tr['fault']})")
    return out


def _lane_events_output(events, symbol, target, max_events=48):
    """Head+tail lane trace: first half and last half, so final output stores stay visible."""
    out = [f"SIMD lane trace ({symbol}, {target}): the words of the arguments as each instruction leaves them in a vector register "
           f"(`x[3]` is 32-bit word 3 of the argument `x`)"]
    if len(events) <= max_events:
        return out + list(events)
    head = max_events // 2
    tail = max_events - head
    out += events[:head]
    out.append(f"  ... ({len(events) - max_events} middle instruction(s) omitted; first {head} and last {tail} of {len(events)} shown)")
    out += events[-tail:]
    return out


def format_refutation(res, symbol):
    if res["status"] == "FALSE":
        base = (f"refused with a proof: counterexample ({symbol}, probe #{res['cases_run']}):\n"
                f"  why:      {res['reason']}\n"
                f"  input:    {res['input']}\n"
                f"  expected: {res['expected']}\n"
                f"  actual:   {res['actual']}")
        if res.get("detail"):
            return base + "\n" + res["detail"]
        return base
    if res["status"] == "inconclusive":
        return f"{symbol}: inconclusive on probe #{res['cases_run']}: {res.get('reason', '')}"
    if res["status"] == "not refuted":
        n = res['cases_run']
        if not n:
            return f"{symbol}: No admissible concrete cases ran; no test result."
        unit = 'case' if n == 1 else 'cases'
        return f"{symbol}: No mismatch in {n} concrete {unit}; not a proof."
    return f"{symbol}: skipped ({res.get('reason', '')})"
