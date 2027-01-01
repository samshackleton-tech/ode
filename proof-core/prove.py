#!/usr/bin/env python3
"""Producer for the verifier in Lean (Core.lean).

Use `ode pack` to deliver a library. During discovery, the producer works on
private statement and proof records. It takes one function at a time, after
those it calls, starting with the author's places. Running the verifier's
rules on the prefix reveals which line is needed next (`need …`). The producer
finds a line, adds it and repeats. How each kind of line is found:

    need entail / branch    a proof of arithmetic, by elimination (../kcheck/kprove.py's derive)
    need compare            which of lt, eq, gt has such a proof
    need shift              exact, where the number shifted to the left is shown to lose no bit, else wrap
    need below              which of lt, ge has such a proof
    need know               a row to give the verifier before an `ensures` of a run of words or before a call:
                            the first of the rows proposed that has such a proof (only `odeprove` proposes
                            rows: the advice is no part of the verifier)
    need spec               which value held to carry over, or which use of a definition to open: each is tried
    need held               which value held is of a use with the same things: each is tried
    a kept register refused the register is left out of the place's `keep`

The finished library carries the records in its .accord.proof section."""
import contextlib
from dataclasses import dataclass
import hashlib, itertools, os, re, subprocess, sys, tempfile, threading, time
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
KCHECK = os.path.join(HERE, "..", "kcheck")
sys.path.insert(0, KCHECK)
import klin, kprove, varith


def _parse_expr(text, fact=False):
    return ode.parse_expr(text, fact=fact)
sys.path.insert(0, HERE)
from statement import (accepted, encode_proof_lines, ordered, question, record_text, records, sexp,
                       sexp_assert, statement, table_for, write_records)
import ode, proof_cache, session

CACHE_STATS = {"hits": 0, "misses": 0}

TABLE = os.path.join(HERE, "..", "core", "x86.tab")
EXE = os.path.join(HERE, ".lake", "build", "bin", "accord-verify-lean")
REGISTERS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
# (x18 is the platform's: `Machine.lean`)
REGISTERS_ARM = ["x0", "x1", "x2", "x3", "sp", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15",
                 "x16", "x17", "", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29", "x30", "x4"]


def locate(statement_path, proof_path, only_fn=None):
    """Run `odeprove --locate` to get (pc_or_None, fn_or_None, message) on a refusal.
    Relied on for nothing: only used for error diagnostics."""
    if not os.path.exists(statement_path) or not os.path.exists(proof_path):
        return None, None, ""
    cmd = [session.EXE, "--locate"] + (["--only", only_fn] if only_fn else []) + [table_for(statement_path), statement_path, proof_path]
    r = subprocess.run(cmd, capture_output=True, text=True)
    out = r.stdout.strip()
    pc, fn = None, None
    body = []
    for line in out.splitlines():
        m = re.fullmatch(r"at \+(\d+)", line.strip())
        if m: pc = int(m.group(1)); continue
        m = re.fullmatch(r"in (\S+)", line.strip())
        if m: fn = m.group(1); continue
        body.append(line)
    return pc, fn, "\n".join(body)


def locate_failure(statement_path, proof_path, msg, symbol=None):
    """Locate only the failed function. Later sections need not exist yet."""
    if symbol is None and (failure := re.search(r'no proof of (\S+) found', msg)):
        symbol = failure[1]
    if statement_path and proof_path:
        pc, fn, detail = locate(statement_path, proof_path, only_fn=symbol)
        if detail and not detail.startswith('shown') and (not symbol or fn == symbol):
            return pc, fn, detail
    at = re.search(r'(?m)^at \+(\d+)\b', msg)
    inside = re.search(r'(?m)^in (\S+)', msg)
    return int(at[1]) if at else None, symbol or (inside[1] if inside else None), msg


def _sites(text):
    """Read whole annotations. A place is a join unless it has a measure."""
    lines = (s for raw in text.splitlines() if (s := raw.split("//")[0].strip()))
    for line in lines:
        m = re.fullmatch(r"wrap \+(0x[0-9a-fA-F]+)", line)
        if m:
            yield "wrap", int(m[1], 16), []
            continue
        m = re.fullmatch(r"(place|check) \+(0x[0-9a-fA-F]+) \{", line)
        if not m:
            raise SystemExit(f"prove: expected a place, check or wrap, not {line!r}")
        kind, pc = m[1], int(m[2], 16)
        body = []
        for field in lines:
            if field == "}":
                break
            if kind == "check" and not field.startswith(("name ", "slot ", "fact ")):
                raise SystemExit(f"prove: a check takes names, slots and facts, not {field!r}")
            if field.startswith("decreases "):
                if kind == "loop":
                    raise SystemExit(f"prove: a place at {pc} has one measure; decreases occurs twice")
                kind = "loop"
            body.append(field)
        else:
            raise SystemExit(f"prove: missing '}}' for {line}")
        yield ("join" if kind == "place" else kind), pc, body


def _vreg_num(r):
    if r.startswith(("xmm", "ymm", "zmm")) and r[3:].isdigit():
        return int(r[3:])
    if r.startswith("v") and r[1:].isdigit():
        return int(r[1:])
    return -1


def places(places_text, keep={}, marked={}, regs=None, marked_result={}, marked_frame={}, marked_frame_result={}, drop_frame={}, loose_frame={}, drop_vec={}, drop_arrays={}, drop_quiet={}):
    """The places as the verifier reads them; `keep`: for a place (by where it is), the registers it might keep
    (a place not in it: all it does not name). A join keeps every stack slot it names but those in `loose_frame` (by where the join is), as it keeps every register but those `keep` leaves out."""
    reg_list = REGISTERS if regs is None else regs
    out = []
    for kind, at, body in _sites(places_text):
        if kind == "wrap":  # Used during search, not a proof declaration.
            continue
        clauses, named, also, memory, ats, slots, kept, kept_vec, dropped = [], [], [], [], [], [], [], [], []
        measure = None
        for line in body:
            m = re.fullmatch(r"keep ((?:\w+ ?)+)", line)
            if m: also += m[1].split(); continue
            m = re.fullmatch(r"keep_slot ((?:-?\d+ ?)+)", line)
            if m: kept += m[1].split(); continue
            m = re.fullmatch(r"keep_vec ((?:\w+ ?)+)", line)
            if m: kept_vec += m[1].split(); continue
            m = re.fullmatch(r"name (\w+) = (\w+)", line)
            if m:
                clauses.append(f"name {m[1]} {m[2]}")
                named.append(m[2])
                continue
            m = re.fullmatch(r"slot (\w+) = (-?\d+)", line)
            if m:
                clauses.append(f"slot {m[1]} {m[2]}")
                slots.append(int(m[2]))
                continue
            m = re.fullmatch(r"at (\w+) = (\w+|-\d+) (\d+) (\d+)( quiet)?", line)
            if m:
                q = "" if m[1] in drop_quiet.get(at, ()) or m[2] in drop_quiet.get(at, ()) else (m[5] or "")
                ats.append(f"at {m[1]} {m[2]} {m[3]} {m[4]}{q}")
                continue
            if line.startswith("fact "):
                clauses.append("fact " + sexp_assert(_parse_expr(line[5:], fact=True)))
                continue
            if line.startswith("decreases "):
                measure = sexp(_parse_expr(line[10:]))
                continue
            m = re.fullmatch(r"drop ((?:\w+ ?)+)", line)
            if m: dropped += m[1].split(); continue
            # An array: a run given to write by its name, or one in the frame by where it begins, counted from the stack pointer at entry.
            m = re.fullmatch(r"array (\w+|-\d+)\[(.+?) \.\. (.+?)\] = (.+?)( all)?( quiet)?", line)
            if m:
                lo, hi, what = map(_parse_expr, m.group(2, 3, 4))
                memory.append(" ".join(["array", m[1], sexp(lo), sexp(hi), sexp(what)]) + (m[5] or "") + ("" if m[1] in drop_quiet.get(at, ()) else m[6] or ""))
                continue
            raise SystemExit(f"prove: cannot read a field of the {kind} at {at}: {line}")

        if kind == "check":
            out.extend([f"check {at}", *clauses])
            continue
        # A place applies on arrival from an instruction. Entry into the
        # function is not such an edge. Check the initial facts separately;
        # the place still governs any subsequent jump to this address.
        if at == 0:
            if memory:
                raise SystemExit("prove: a place at entry cannot assert a written range")
            if not ats and (measure is not None or any(c.startswith("fact ") for c in clauses)):
                out.extend(["check 0", *clauses])
                if measure is not None:
                    out.append(f"fact (bin >= {measure} (num 0))")

        # Emit after the last field. A measure does not end the block.
        join = kind == "join"
        out.extend([f"{'join' if join else 'place'} {at}", *ats, *clauses])
        out.append("keep " + " ".join(r for r in reg_list if r and (join or r not in named or r in also)
                                       and r in keep.get(at, reg_list)))
        saved = [o for o in slots if o not in loose_frame.get(at, [])] if join else kept
        if saved: out.append("keep_slot " + " ".join(map(str, saved)))
        if drop_frame.get(at): out.append("drop_slot " + " ".join(map(str, drop_frame[at])))
        dropped += drop_arrays.get(at, [])
        if dropped: out.append("drop_array " + " ".join(dropped))
        kv = [r for r in kept_vec if _vreg_num(r) not in drop_vec.get(at, ())]
        if kv: out.append("keep_vec " + " ".join(kv))
        if marked.get(at): out.append("marked " + " ".join(marked[at]))
        if marked_result.get(at): out.append("marked_result " + " ".join(marked_result[at]))
        if marked_frame.get(at): out.append("marked_frame " + " ".join(map(str, marked_frame[at])))
        if marked_frame_result.get(at): out.append("marked_frame_result " + " ".join(map(str, marked_frame_result[at])))
        if measure is not None: out.append("decreases " + measure)
        out.extend(memory)
    return out


def lin(numbers):
    k, cs = numbers[0], numbers[1:]
    return klin.Lin([(f"v{i:05d}", c) for i, c in enumerate(cs) if c], k)


_ROW_CACHE = {}


def parse_row(s, sparse=False):
    """Parse one `odeprove` row payload (sparse `<k> <i:c> ...` or dense `<k> <c0> ...`) into a `klin.Lin`,
    cached across queries because >99% of fact rows repeat unchanged across `need` steps."""
    key = (sparse, s)
    hit = _ROW_CACHE.get(key)
    if hit is not None:
        return hit
    parts = s.split()
    if sparse:
        k = int(parts[0])
        terms = []
        for tok in parts[1:]:
            i_s, c_s = tok.split(":")
            c = int(c_s)
            if c:
                terms.append((f"v{int(i_s):05d}", c))
        res = klin.Lin(terms, k)
    else:
        res = lin([int(x) for x in parts])
    if len(_ROW_CACHE) >= 32768:
        _ROW_CACHE.clear()
    _ROW_CACHE[key] = res
    return res


def row_text(c, k):
    """Canonical sparse proof row `CONST [COL:COEF ...]` (strictly increasing nonzero columns)."""
    nz = sorted((int(n[1:]), v) for n, v in c.items() if v)
    if not nz:
        return str(k)
    return str(k) + " " + " ".join(f"{i}:{v}" for i, v in nz)


def proof_text(proof):
    """One atomic relocatable arithmetic proof record (`Q <r0> ; <r1> [| i a j b d ...]`) before
    row-dictionary encoding. Prunes any starting rows or intermediate steps not reachable from the
    final contradiction step."""
    starts, steps = proof
    n_starts = len(starts)
    if steps:
        need = {n_starts + len(steps) - 1}
        for si in range(len(steps) - 1, -1, -1):
            idx = n_starts + si
            if idx in need:
                i, _a, j, _b = steps[si]
                need.add(i); need.add(j)
        used_starts = [k for k in range(n_starts) if k in need]
        used_steps = [si for si in range(len(steps)) if (n_starts + si) in need]
        remap = {}
        for new_i, old_i in enumerate(used_starts):
            remap[old_i] = new_i
        for new_s, old_s in enumerate(used_steps):
            remap[n_starts + old_s] = len(used_starts) + new_s
        starts = [starts[k] for k in used_starts]
        steps = [(remap[steps[si][0]], steps[si][1], remap[steps[si][2]], steps[si][3]) for si in used_steps]
    r_strs = [row_text(c, k) for c, k in starts]
    rows = [(dict(c), k) for c, k in starts]
    s_parts = []
    for i, a, j, b in steps:
        g = 0
        for n in set(rows[i][0]) | set(rows[j][0]): g = gcd(g, abs(a * rows[i][0].get(n, 0) + b * rows[j][0].get(n, 0)))
        rows.append(varith.combine(rows[i], a, rows[j], b))
        s_parts.append(f"{i} {a} {j} {b} {max(g, 1)}")
    head = "Q " + " ; ".join(r_strs)
    return [head + (" | " + " ".join(s_parts) if s_parts else "")]


def bearing(system, seed):
    """The rows that bear on the row at `seed`: those that share an unknown with it, and those that share one
    with these, and so on; in the order given."""
    names, chosen = set(n for n, _ in system[seed].c), {seed % len(system)}
    while True:
        more = [k for k, f in enumerate(system) if k not in chosen and any(n in names for n, _ in f.c)]
        if not more: break
        chosen.update(more)
        for k in more: names.update(n for n, _ in system[k].c)
    return [f for k, f in enumerate(system) if k in chosen]


def derive_eq(system, limit=30000, last=frozenset(), sub_unit=False, stats=None):
    """As kprove.derive (a proof that the rows cannot all hold, or None), with the equalities used first. An
    equality is a row given together with its opposite. Where it has an unknown once (multiple 1 or -1) that
    no row multiplies (`last`: the unknowns some row multiplies), that unknown is put out of every other row
    by adding the equality to it, so many times; the rows stay as many as they were. What is left goes by
    elimination, the multiplied unknowns last."""
    norm = klin.Facts.norm
    how, live = {}, []
    real_work = len(system)
    for f in system:
        if f not in how: how[f] = None; live.append(f)
    def done(final):
        if stats is not None:
            stats[0] += real_work
        index = {}
        def visit(f):
            if f in index: return
            h = how[f]
            if h is not None: visit(h[0]); visit(h[2])
            index[f] = None
        visit(final)
        used = list(index)
        starts = [f for f in used if how[f] is None]
        if system[-1] in starts: starts.remove(system[-1])
        starts.append(system[-1])
        for k, f in enumerate(starts): index[f] = k
        steps = []
        for f in used:
            if how[f] is not None:
                p, a, q, b = how[f]; index[f] = len(starts) + len(steps); steps.append((index[p], a, index[q], b))
        if how[final] is None: k = starts.index(final); steps.append((k, 1, k, 1))
        return [kprove.row(f) for f in starts], steps
    for f in live:
        if not f.c and f.k < 0: return done(f)
    rows = [f for f in live if f.c]
    again = True
    while again:
        real_work += len(rows)
        again = False
        have = set(rows)
        for p in rows:
            n = -p
            if n not in have: continue
            once = [s for s, a in p.c if abs(a) == 1 and (s not in last or (sub_unit and len(p.c) == 1))]
            if not once: continue
            s = once[0]
            up, down = (p, n) if p.get(s) > 0 else (n, p)          # up: +s ...; down: -s ...
            new = []
            for r in rows:
                if r is p or r is n or r == p or r == n: continue
                b = r.get(s, 0)
                if b:
                    real_work += 1
                    e = down if b > 0 else up
                    made = norm(r + e.scale(abs(b)))
                    if made not in how: how[made] = (r, 1, e, abs(b))
                    if not made.c:
                        if made.k < 0: return done(made)
                        continue
                    r = made
                new.append(r)
            rows, again = list(dict.fromkeys(new)), True
            break
    rows = dict.fromkeys(rows)
    work = 0
    while rows:
        real_work += len(rows)
        if sub_unit:
            # Substitute any newly derived single-variable integer equality (`+s + k >= 0` and `-s - k >= 0`),
            # e.g. a quotient `q == 0` produced by `gcd` rounding in `norm`, before Fourier-Motzkin eliminates
            # other variables and loses the exposed integer divisor.
            fixed = None
            for f in rows:
                if len(f.c) == 1 and abs(f.c[0][1]) == 1 and (-f) in rows:
                    fixed = (f, -f, f.c[0][0])
                    break
            if fixed is not None:
                p, n, s = fixed
                up, down = (p, n) if p.c[0][1] > 0 else (n, p)
                new_rows = {}
                for r in rows:
                    if r == p or r == n: continue
                    b = r.get(s, 0)
                    if b:
                        real_work += 1
                        e = down if b > 0 else up
                        made = norm(r + e.scale(abs(b)))
                        if made not in how: how[made] = (r, 1, e, abs(b))
                        if not made.c:
                            if made.k < 0: return done(made)
                            continue
                        r = made
                    new_rows[r] = None
                rows = new_rows
                continue
        count = {}
        for f in rows:
            for s, a in f.c:
                p = count.setdefault(s, [0, 0]); p[0 if a > 0 else 1] += 1
        s = min(count, key=lambda s: (s in last, count[s][0] * count[s][1], s))
        rows, pos, neg = kprove.split_rows(rows, s)
        pairs = len(pos) * len(neg)
        work += pairs
        if len(rows) + pairs > limit or work > limit:
            if stats is not None:
                stats[0] += real_work
            return None
        for p, a in pos:
            for n, b in neg:
                real_work += 1
                g = gcd(a, b)
                r = norm(p.scale(b // g) + n.scale(a // g))
                if r not in how: how[r] = (p, b // g, n, a // g)
                if not r.c:
                    if r.k < 0: return done(r)
                else: rows[r] = None
    if stats is not None:
        stats[0] += real_work
    return None


def near(system, seed, steps):
    """The rows within so many steps of the row at `seed`: a row is one step from a row it shares an unknown with."""
    names, chosen = set(n for n, _ in system[seed].c), {seed}
    for _ in range(steps):
        more = [k for k, f in enumerate(system) if k not in chosen and any(n in names for n, _ in f.c)]
        if not more: break
        chosen.update(more)
        for k in more: names.update(n for n, _ in system[k].c)
    return [f for k, f in enumerate(system) if k in chosen]


FOUND = {}                # (the rows, the seed, quick) -> (what was found, deterministic solver cost)
_SOLVER_TLS = threading.local()


def get_solver_work():
    """Return this thread's cumulative deterministic arithmetic solver work counter."""
    return getattr(_SOLVER_TLS, "work", 0)


def _add_solver_work(delta):
    _SOLVER_TLS.work = getattr(_SOLVER_TLS, "work", 0) + delta


def _strip_isolated_bounds(system):
    """Drop single-variable non-contradictory bound rows (e.g. `0 <= v <= 2^64-1` for unused registers)
    whose variable appears in no multi-variable row. Preserves satisfiability identically."""
    multi = set()
    singles = {}
    for f in system:
        if len(f.c) > 1:
            for n, _ in f.c:
                multi.add(n)
        elif len(f.c) == 1:
            n, a = f.c[0]
            singles.setdefault(n, []).append((a, f.k))
    dead_vars = set()
    for n, bs in singles.items():
        if n in multi:
            continue
        # The interval must contain a whole number. The rational
        # interval 1/2 <= x <= 1/2 is nonempty but refutes the path.
        lo = max((-(k // a) for a, k in bs if a > 0), default=None)
        hi = min((k // -a for a, k in bs if a < 0), default=None)
        if lo is None or hi is None or lo <= hi:
            dead_vars.add(n)
    if not dead_vars:
        return system
    return [f for f in system if not (len(f.c) == 1 and f.c[0][0] in dead_vars)]


def derive_divmod(system, limit=4000, stats=None):
    """Equality + bound-propagation + quotient-last elimination for packed bitfields and
    chained div/mod formulas (e.g. `(w >> 16) & 255` over `w = ((a0<<6|a1)<<6|a2)<<6|a3`).
    Relied on for nothing: every returned refutation is checked by the verifier."""
    norm = klin.Facts.norm
    how, live = {}, []
    real_work = len(system)
    for f in system:
        if f not in how: how[f] = None; live.append(f)
    def done(final):
        if stats is not None:
            stats[0] += real_work
        index = {}
        def visit(f):
            if f in index: return
            h = how[f]
            if h is not None: visit(h[0]); visit(h[2])
            index[f] = None
        visit(final)
        used = list(index)
        starts = [f for f in used if how[f] is None]
        if system[-1] in starts: starts.remove(system[-1])
        starts.append(system[-1])
        for k, f in enumerate(starts): index[f] = k
        steps = []
        for f in used:
            if how[f] is not None:
                p, a, q, b = how[f]; index[f] = len(starts) + len(steps); steps.append((index[p], a, index[q], b))
        if how[final] is None: k = starts.index(final); steps.append((k, 1, k, 1))
        return [kprove.row(f) for f in starts], steps
    for f in live:
        if not f.c and f.k < 0: return done(f)
    rows = [f for f in live if f.c]
    if not rows:
        if stats is not None:
            stats[0] += real_work
        return None
    seed_row = system[-1]
    goal_vars = {v for v, _ in seed_row.c}

    # Step 0: iteratively drop provably dead div/mod leaf equations (`x = D*q + r` where a
    # wide-bounded quotient/dividend pair appears only in `{f, -f}` and not in the goal).
    # Dropping rows is always sound because any contradiction from a subset refutes `system`.
    changed = True
    while changed:
        changed = False
        multi_by_var = {}
        for f in rows:
            if len(f.c) > 1:
                for v, _ in f.c: multi_by_var.setdefault(v, []).append(f)
        ub_map = {}
        for r in rows:
            if len(r.c) == 1 and r.c[0][1] == -1:
                u = r.c[0][0]; ub_map[u] = min(ub_map.get(u, 1 << 100), r.k)
        drop_eqs = set()
        for f in rows:
            if len(f.c) <= 1 or f in drop_eqs: continue
            uniq_big = [(u, a) for u, a in f.c if abs(a) > 1 and u not in goal_vars and len(multi_by_var.get(u, [])) == 2]
            uniq_one = [(u, a) for u, a in f.c if abs(a) == 1 and u not in goal_vars and len(multi_by_var.get(u, [])) == 2]
            if any(ab * ao > 0 and ub_map.get(ub_u, 1 << 100) >= 256 for ub_u, ab in uniq_big for _, ao in uniq_one):
                drop_eqs.add(f); drop_eqs.add(-f)
        if drop_eqs:
            rows = [f for f in rows if f not in drop_eqs]; changed = True

    # Step 0.5: multi-variable upper-bound cancellation (e.g. `rbelow` 8-byte word bounds
    # `K - (b0 + 256*b1 + ... + 2^56*b7) >= 0` added to `b0 + ... + carry - D*q - r >= 0`
    # cancels all 8 byte variables in one step so Step 1 derives exact carry bounds immediately).
    work = 0  # Cancellation and final elimination share the pair budget.
    multi_ubs = [r for r in rows if 2 <= len(r.c) <= 10 and all(a < 0 for _, a in r.c)]
    if multi_ubs:
        ub_maps = [(u, dict(u.c)) for u in multi_ubs]
        added_05 = []
        for f in rows:
            if len(f.c) < 3 or not any(a > 0 for _, a in f.c):
                continue
            f_map = dict(f.c)
            for u, um in ub_maps:
                # A failed match costs a probe too. Charge before inspection.
                if work >= limit:
                    if stats is not None:
                        stats[0] += real_work
                    return None
                work += 1
                real_work += 1
                if len(um) > len(f_map):
                    continue
                m_val = None
                ok_sub = True
                for v, ua in um.items():
                    fa = f_map.get(v, 0)
                    if fa <= 0 or fa % (-ua) != 0:
                        ok_sub = False
                        break
                    q = fa // (-ua)
                    if m_val is None:
                        m_val = q
                    elif m_val != q:
                        ok_sub = False
                        break
                if ok_sub and m_val is not None:
                    comb = norm(f + u.scale(m_val))
                    if comb not in how:
                        how[comb] = (f, 1, u, m_val)
                    if not comb.c:
                        if comb.k < 0:
                            return done(comb)
                        continue  # A true constant has no variable left to eliminate.
                    added_05.append(comb)
        if added_05:
            rows = list(dict.fromkeys(rows + added_05))

    # Step 1: iterative single-variable bound propagation + integer `gcd` floor cuts
    # (derives e.g. `w <= 16777215 => q1 <= 255 => q2 == 0` before Fourier-Motzkin drops `q2`).
    lb, ub = {}, {}
    def record(f):
        if len(f.c) == 1:
            v, a = f.c[0]
            if abs(a) > 1:
                nf = norm(f + f)
                if nf not in how: how[nf] = (f, 1, f, 1)
                f = nf
                if not f.c: return False
                v, a = f.c[0]
            if a == 1:
                val = -f.k
                if v not in lb or val > lb[v][0]: lb[v] = (val, f); return True
            elif a == -1:
                val = f.k
                if v not in ub or val < ub[v][0]: ub[v] = (val, f); return True
        return False
    def check_contra(v):
        if v in lb and v in ub and lb[v][0] > ub[v][0]:
            cc = norm(lb[v][1] + ub[v][1])
            if cc not in how: how[cc] = (lb[v][1], 1, ub[v][1], 1)
            return cc
        return None
    for f in list(rows):
        if record(f):
            cc = check_contra(f.c[0][0])
            if cc is not None: return done(cc)
    changed, iters = True, 0
    while changed and iters < 32:
        changed = False; iters += 1
        for f in list(rows):
            if len(f.c) < 2: continue
            missing = []
            for v, c in f.c:
                if (c > 0 and v not in ub) or (c < 0 and v not in lb):
                    missing.append(v)
                    if len(missing) > 1: break
            if len(missing) > 1: continue
            targets = missing if len(missing) == 1 else [v for v, _ in f.c]
            for tv in targets:
                cur = f
                for u, _ in f.c:
                    if u == tv: continue
                    # Dividing out a common factor at the previous step can
                    # change every multiplier that remains.
                    c = cur.get(u)
                    b_row = ub[u][1] if c > 0 else lb[u][1]
                    m = c if c > 0 else -c
                    nxt = norm(cur + b_row.scale(m))
                    if nxt not in how: how[nxt] = (cur, 1, b_row, m)
                    cur = nxt
                if not cur.c and cur.k < 0: return done(cur)
                if record(cur):
                    rows.append(cur); changed = True
                    cc = check_contra(cur.c[0][0])
                    if cc is not None: return done(cc)

    # Step 1.5: nested Euclidean division quotient-matching (`X = d*q1 + r1`, `X = (k*d)*q2 + r2`,
    # `q1 = k*q1p + r1p` with `0 <= r1 < d`, `0 <= r2 < k*d`, `0 <= r1p < k` => `q1p == q2` via 2 GCD cuts).
    # `X` is one unknown or a sum of multiples (a number that has wrapped can be `2^k * r`): the terms above zero are its key.
    have_s = set(rows)
    divs_by_x = {}
    for f in rows:
        if f.k != 0 or not 3 <= len(f.c) <= 12 or (-f) not in have_s:
            continue
        x = tuple((v, a) for v, a in f.c if a > 0)
        neg1 = [v for v, a in f.c if a == -1]
        big = [(v, -a) for v, a in f.c if a <= -2]
        if x and len(neg1) == 1 and len(big) == 1:
            r, (q, d) = neg1[0], big[0]
            if r in lb and r in ub and lb[r][0] >= 0 and ub[r][0] <= d - 1:
                divs_by_x.setdefault(x, []).append((d, q, r, f, -f))

    def _comb(p, a, q_row, b):
        res = norm(p.scale(a) + q_row.scale(b))
        if res not in how:
            how[res] = (p, a, q_row, b)
        return res

    for x, dlist in divs_by_x.items():
        if len(dlist) < 2:
            continue
        for d, q1, r1, p1, n1 in dlist:
            sub = divs_by_x.get(((q1, 1),))
            if not sub:
                continue
            for D, q2, r2, p2, n2 in dlist:
                if D <= d or D % d != 0:
                    continue
                k = D // d
                for dk, q1p, r1p, p3, n3 in sub:
                    if dk != k:
                        continue
                    t1 = _comb(_comb(n1, 1, p2, 1), 1, n3, d)
                    t1 = _comb(_comb(_comb(t1, 1, ub[r1p][1], d), 1, ub[r1][1], 1), 1, lb[r2][1], 1)
                    if not t1.c and t1.k < 0:
                        return done(t1)
                    if t1.c:
                        rows.append(t1)
                    t2 = _comb(_comb(p1, 1, n2, 1), 1, p3, d)
                    t2 = _comb(_comb(_comb(t2, 1, lb[r1p][1], d), 1, lb[r1][1], 1), 1, ub[r2][1], 1)
                    if not t2.c and t2.k < 0:
                        return done(t2)
                    if t2.c:
                        rows.append(t2)

    def _subst_var(rows_in, p, n, s):
        up, down = (p, n) if dict(p.c)[s] > 0 else (n, p)
        new = []
        for r in rows_in:
            if r == p or r == n:
                continue
            b = dict(r.c).get(s, 0)
            if b:
                e = down if b > 0 else up
                made = _comb(r, 1, e, abs(b))
                if not made.c:
                    if made.k < 0:
                        return None, made
                    continue
                r = made
            new.append(r)
        return list(dict.fromkeys(new)), None

    # Step 1.6: residue-split Euclidean quotient cuts for packed words with repeated variables
    # (e.g., `a + 256*b + 2^32*b + 2^40*a == 256*q + r` where `c_a = 1 + 2^40` has `gcd(c_a, 256) = 1`).
    # Combining with `lb`/`ub` on `r` and nonzero-residue variables makes every remaining coefficient
    # divisible by `D`; when `floor(K_hi / D) + floor(K_lo / D) == 0`, `norm()` yields exact `q = ...`
    # and substituting `q` collapses `r` and feeds the next byte in the chain.
    split_again = True
    split_iters = 0
    while split_again and split_iters < 16:
        split_again = False
        split_iters += 1
        have_sp = set(rows)
        for p in list(rows):
            n = -p
            if n not in have_sp or len(p.c) < 3 or len(p.c) > 12:
                continue
            rem_cands = [v for v, a in p.c if a == -1 and v in lb and v in ub and lb[v][0] >= 0]
            if not rem_cands:
                continue
            q_cands = sorted((( -a, v) for v, a in p.c if a <= -2))
            found_eq = None
            for d, qv in q_cands:
                for rv in rem_cands:
                    if ub[rv][0] >= d:
                        continue
                    ok = True
                    res_terms = []
                    for u, c in p.c:
                        if u == qv or u == rv:
                            continue
                        rem = c % d
                        if rem > d // 2 and c < 0:
                            rem -= d
                        if rem != 0:
                            if u not in lb or u not in ub:
                                ok = False
                                break
                            res_terms.append((u, rem))
                    if not ok:
                        continue
                    t_hi = _comb(p, 1, lb[rv][1], 1)
                    t_lo = _comb(n, 1, ub[rv][1], 1)
                    for u, rem in res_terms:
                        cur_d_hi = -dict(t_hi.c).get(qv, 0)
                        if cur_d_hi > 0 and d % cur_d_hi == 0 and rem % (d // cur_d_hi) == 0:
                            r_eff = rem // (d // cur_d_hi)
                            t_hi = _comb(t_hi, 1, ub[u][1] if r_eff > 0 else lb[u][1], abs(r_eff))
                        cur_d_lo = dict(t_lo.c).get(qv, 0)
                        if cur_d_lo > 0 and d % cur_d_lo == 0 and rem % (d // cur_d_lo) == 0:
                            r_eff = rem // (d // cur_d_lo)
                            t_lo = _comb(t_lo, 1, lb[u][1] if r_eff > 0 else ub[u][1], abs(r_eff))
                    if not t_hi.c and t_hi.k < 0:
                        return done(t_hi)
                    if not t_lo.c and t_lo.k < 0:
                        return done(t_lo)
                    if t_hi.c and t_hi == -t_lo and dict(t_hi.c).get(qv) in (1, -1):
                        found_eq = (t_hi, t_lo, qv)
                        break
                if found_eq is not None:
                    break
            if found_eq is not None:
                t_hi, t_lo, qv = found_eq
                rows, contra = _subst_var(rows + [t_hi, t_lo], t_hi, t_lo, qv)
                if contra is not None:
                    return done(contra)
                split_again = True
                break

    # Step 2: substitute exact unit-coeff equalities (single-var `q == 0` first, then defining `x = D*q + r`).
    again = True
    while again:
        again = False; have = set(rows); cand = None; other_mult = {}
        for r in rows:
            for u, a in r.c:
                if abs(a) > 1: other_mult[u] = max(other_mult.get(u, 0), abs(a))
        for p in rows:
            n = -p
            if n not in have: continue
            once = [s for s, a in p.c if abs(a) == 1]
            if not once: continue
            has_mult = any(abs(a) > 1 for _, a in p.c)
            score = (0 if len(p.c) == 1 else (1 if has_mult else 2), len(p.c))
            s = min(once, key=lambda u: (other_mult.get(u, 0), u))
            if cand is None or score < cand[0]:
                cand = (score, p, n, s)
                if score[0] == 0: break
        if cand is not None:
            _, p, n, s = cand
            rows, contra = _subst_var(rows, p, n, s)
            if contra is not None:
                return done(contra)
            again = True

    # Step 2.5: matching-linear-form quotient cuts (`+S - D*q1 + k1 >= 0` and `-S + D*q2 + k2 >= 0`
    # => `D*(q2 - q1) + (k1 + k2) >= 0` => `q2 >= q1` via `norm()` without expanding `S`).
    lo_s, hi_s = {}, {}
    for f in rows:
        if len(f.c) < 3:
            continue
        max_a = max(abs(a) for _, a in f.c)
        big = [(v, a) for v, a in f.c if abs(a) == max_a]
        if len(big) != 1 or max_a < 2:
            continue
        qv, qa = big[0]
        rest = tuple((v, a) for v, a in f.c if v != qv)
        if qa < 0:
            lo_s.setdefault((rest, max_a), []).append((f, qv))
        else:
            neg_rest = tuple((v, -a) for v, a in rest)
            hi_s.setdefault((neg_rest, max_a), []).append((f, qv))
    cut_added = []
    for key, los in lo_s.items():
        his = hi_s.get(key)
        if not his:
            continue
        for f_lo, q1 in los:
            for f_hi, q2 in his:
                if q1 == q2:
                    continue
                r = _comb(f_lo, 1, f_hi, 1)
                if not r.c and r.k < 0:
                    return done(r)
                if r.c:
                    cut_added.append(r)
    if cut_added:
        rows = list(dict.fromkeys(rows + cut_added))
        have_c = set(rows)
        for p in list(rows):
            if len(p.c) == 2 and (-p) in have_c and abs(p.c[0][1]) == 1 and abs(p.c[1][1]) == 1:
                rows, contra = _subst_var(rows, p, -p, p.c[0][0])
                if contra is not None:
                    return done(contra)
                have_c = set(rows)

    # Step 3: Fourier-Motzkin keeping largest-coefficient quotients last so `norm()` triggers exact cuts.
    rows = dict.fromkeys(rows)
    while rows:
        fixed = None
        for f in rows:
            if len(f.c) == 1 and abs(f.c[0][1]) == 1 and (-f) in rows:
                fixed = (f, -f, f.c[0][0]); break
        if fixed is not None:
            p, n, s = fixed
            up, down = (p, n) if p.c[0][1] > 0 else (n, p)
            new_rows = {}
            for r in rows:
                if r == p or r == n: continue
                b = dict(r.c).get(s, 0)
                if b:
                    e = down if b > 0 else up
                    made = norm(r + e.scale(abs(b)))
                    if made not in how: how[made] = (r, 1, e, abs(b))
                    if not made.c:
                        if made.k < 0: return done(made)
                        continue
                    r = made
                new_rows[r] = None
            rows = new_rows; continue
        count = {}; cur_max = {}
        real_work += len(rows)
        for f in rows:
            for s, a in f.c:
                p = count.setdefault(s, [0, 0]); p[0 if a > 0 else 1] += 1
                cur_max[s] = max(cur_max.get(s, 0), abs(a))
        s = min(count, key=lambda s: (cur_max[s], count[s][0] * count[s][1], s))
        rows, pos, neg = kprove.split_rows(rows, s)
        pairs = len(pos) * len(neg); work += pairs
        if len(rows) + pairs > limit or work > limit:
            if stats is not None:
                stats[0] += real_work
            return None
        for p, a in pos:
            for n, b in neg:
                real_work += 1
                g = gcd(a, b)
                r = norm(p.scale(b // g) + n.scale(a // g))
                if r not in how: how[r] = (p, b // g, n, a // g)
                if not r.c:
                    if r.k < 0: return done(r)
                else: rows[r] = None
    if stats is not None:
        stats[0] += real_work
    return None


def refutation(system, seed=-1, quick=False):
    """A proof that the rows (each >= 0) cannot all hold, or None; `seed`: the row asked about (the goal's, or the
    newest fact). Try the connected component (`bearing`) first — skipping dozens of unused register bounds on
    arm64/x86-64 — then fall back to the stripped full system only for disconnected contradictions."""
    if not system: return None
    seed_row = system[seed % len(system)]
    clean = _strip_isolated_bounds(system)
    if not clean: return None
    key = (tuple(clean), seed_row, quick)
    if key not in FOUND:
        st = [0]
        # A false constant conclusion asks us to refute the path. It
        # shares no variable with any premise, so use the full system.
        seed_i = clean.index(seed_row) if seed_row.c and seed_row in clean else -1
        rows = bearing(clean, seed_i) if seed_i >= 0 else clean
        found = kprove.derive(rows, 600, stats=st)
        if not found and len(rows) < len(clean):
            found = kprove.derive(clean, 600, stats=st)
        if not found and quick and seed_i >= 0:
            # Use each fixed value as it appears, including a quotient
            # exposed by an integer cut. One neighborhood, one order: the
            # quotients last, as below, or the proof multiplies them out.
            close = near(clean, seed_i, 2)
            last_q = frozenset(n for f in close if f != seed_row for n, c in f.c if abs(c) > 1)
            found = derive_eq(close, 600, last=last_q, sub_unit=True, stats=st)
        if not found and not quick:
            if seed_i >= 0:                # the equalities first, on the rows near the one asked about
                tried = None
                for steps in (2, 3, 4, 6):
                    close = near(clean, seed_i, steps)
                    if close == tried: break
                    tried = close
                    last_q = frozenset(n for f in close if f != seed_row for n, c in f.c if abs(c) > 1)
                    found = derive_eq(close, 12000, last=last_q, stats=st)
                    if not found:
                        found = derive_eq(close, 12000, last=last_q, sub_unit=True, stats=st)
                    if not found and last_q and len(close) <= 45:
                        found = derive_eq(close, 1200, last=frozenset(), stats=st)
                    if found: break
            if not found and seed_i >= 0:
                for room in (12000,):                  # the rows near the one asked about, the quotients left for last
                    tried = None
                    for steps in (1, 2, 3, 4):
                        close = near(clean, seed_i, steps)
                        if close == tried or len(close) == len(rows): break
                        tried = close
                        last_q = frozenset(n for f in close if f != seed_row for n, c in f.c if abs(c) > 1)
                        found = kprove.derive(close, room, last=last_q, stats=st)
                        if found: break
                    if found: break
            if not found:
                # Eliminate low positions before high ones. As the last
                # coefficient at each position goes, exact division of the
                # others exposes the next position. No change to the rule.
                weight = {}
                for f in rows:
                    for name, c in f.c:
                        if abs(c) > 1:
                            weight[name] = max(weight.get(name,1),abs(c))
                if weight:
                    found = kprove.derive(rows, 3000, order=lambda v:(weight.get(v,1),v), stats=st)
            if not found and len(rows) <= 900:
                have_r = set(rows)
                div_eqs = sum(1 for f in rows if len(f.c) >= 3 and (-f) in have_r and any(abs(c) >= 4 for _, c in f.c))
                if div_eqs >= 4:
                    found = derive_divmod(rows, 4000, stats=st)
            if not found:
                found = kprove.derive(rows, 12000, stats=st)
        if len(FOUND) >= 8192:
            FOUND.clear()
        FOUND[key] = (found, st[0])
    res, cost = FOUND[key]
    _add_solver_work(cost)
    return res


def negation(g): return klin.Lin([(n, -c) for n, c in g.c], -g.k - 1)


class NeedSign(Exception):
    """The trial that merged the two signs needs a case at a return."""


class Unkept(Exception): pass


class UnkeptFrame(Exception): pass      # at a place/join, a branch-local or dead stack slot differs across arrivals


class UnkeptVec(Exception): pass        # at a place/join, a kept vector register differs or is out of scope across arrivals


class DropArray(Exception): pass        # at a place/join, what was known of an output differs across arrivals


class DropQuiet(Exception): pass        # at a place, what an array holds may depend on values kept out of the trace


class Marked(Exception): pass           # at a place, a register may depend on a value kept out of the trace that did not on first coming there


class MarkedResult(Exception): pass     # the same, during the `result depends on` pass


class MarkedFrame(Exception): pass      # at a place, a stack slot may depend on a value kept out of the trace


class MarkedFrameResult(Exception): pass  # the same, during the `result depends on` pass


class GaveUp(Exception): pass           # a search limit was reached
class NoPlace(Exception): pass          # a path looped back to the same instruction repeatedly with no place


_NO_DEST_OPS = frozenset({
    ".cmp", ".cmpi", ".cmpr", ".test", ".tst",
    ".push", ".str", ".str8", ".str32", ".str64", ".str64_sp", ".str128", ".str128_sp", ".st1",
    ".jmp", ".je", ".jne", ".jb", ".jae", ".ja", ".jbe",
    ".b", ".beq", ".bne", ".bhs", ".blo", ".bhi", ".bls",
    ".ret", ".nop", ".vzeroupper", ".prefetch",
    ".prefetcht0", ".prefetcht0i", ".prefetchnta",
    ".prfm_l1", ".prfm_strm",
    ".xstorent", ".zstorent", ".stnp64", ".stnp128",
})
_UNCOND_EXIT_OPS = frozenset({".ret", ".jmp", ".b"})


def fn_statement_info(statement_path, symbol, reg_list):
    """Extract (trace_exprs, instrs, written_at, has_range_ensures) for this function.
    `instrs`: list of (pc, next_pc, op, regs_used) in statement order.
    `written_at`: list of (pc, next_pc, op, target_or_none, dest_regs) for keep pre-seeding."""
    trace_exprs, instrs, raw_ins, cur = [], [], [], None
    has_range_ensures = False
    reg_set = set(reg_list)
    is_arm = ("x0" in reg_set)
    default_keeps = ({"x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29", "sp"}
                     if is_arm else {"rbx", "rbp", "r12", "r13", "r14", "r15", "rsp"})
    fn_keeps = {}
    with open(statement_path, 'rb') as f:
        for raw in records(f.read()):
            line = raw.strip(' ')
            if not line: continue
            parts = line.split()
            if parts[0] == "fn" and len(parts) >= 2:
                cur = parts[1]; continue
            if parts[0] == "keeps" and cur is not None:
                fn_keeps[cur] = set(parts[1:]) | ({"sp"} if is_arm else {"rsp"})
                continue
            if cur != symbol: continue
            if parts[0] == "ensures":
                has_range_ensures = True
            elif parts[0] == "traceexpr":
                trace_exprs.append(line[len("traceexpr "):].strip())
            elif parts[0] == "i" and len(parts) >= 4:
                pc, nxt, op = int(parts[1]), int(parts[2]), parts[3]
                regs, dests, target = [], set(), None
                for tok in parts[4:]:
                    v = tok.strip("().")
                    if v in reg_set and v not in regs:
                        regs.append(v)
                if op in (".call", ".bl") and len(parts) >= 5:
                    callee = parts[4].strip("().")
                    ck = fn_keeps.get(callee, default_keeps)
                    dests |= (reg_set - ck)
                    if op == ".bl" and "x30" in reg_set: dests.add("x30")
                elif op in (".jmp", ".je", ".jne", ".jb", ".jae", ".ja", ".jbe",
                            ".b", ".beq", ".bne", ".bhs", ".blo", ".bhi", ".bls"):
                    if len(parts) >= 5:
                        try: target = int(parts[4], 0)
                        except ValueError: pass
                elif op not in _NO_DEST_OPS and not (op == ".mov" and len(parts) >= 6 and "(.mem" in parts[5]):
                    # First register token in operand list is the written destination GPR
                    if regs:
                        dests.add(regs[0])
                instrs.append((pc, nxt, op, regs))
                raw_ins.append((pc, nxt, op, target, dests))
    return trace_exprs, instrs, raw_ins, has_range_ensures


def loop_written_regs(raw_ins, at, reg_list):
    """Registers NOT modified on instructions that can reach `at` via a back-edge (always keeping sp/rsp)."""
    preds = {}
    for pc, nxt, op, target, _ in raw_ins:
        if op not in _UNCOND_EXIT_OPS:
            preds.setdefault(nxt, []).append(pc)
        if target is not None:
            preds.setdefault(target, []).append(pc)
    # Backward BFS from `at` restricted to pc >= at (loop body)
    seen, stack = set(), [p for p in preds.get(at, ()) if p >= at]
    while stack:
        u = stack.pop()
        if u in seen or u < at: continue
        seen.add(u)
        for p in preds.get(u, ()):
            if p >= at and p not in seen:
                stack.append(p)
    written = set()
    for pc, _, _, _, dests in raw_ins:
        if pc in seen:
            written |= dests
    written.discard("rsp"); written.discard("sp")
    return [r for r in reg_list if r not in written]


# Closed verifier protocol vocabulary (`Core.lean` / `odeprove`).
# Every `odeprove` reply is parsed ONCE at the boundary by `parse_reply()`.
NEED_KINDS = frozenset({
    "entail", "branch", "branch_neq", "compare", "below", "shift",
    "samebyte", "spansplit", "same", "know", "spec", "held", "mut_match", "disj", "words", "value", "either",
})

# Subset of SPEC_LOCAL_REFUSALS that specifically mean a `t held k` candidate did not match
# (never a real failure of `t open` itself, unlike `a use of a definition opened where a number is needed`).
HELD_MISMATCH_REFUSALS = (
    "refused: the value held is of another use",
    "refused: two uses of a definition with other things",
)

# Exact `Core.lean` refusal prefixes that are speculative / branch-local inside `need spec` / `need held`
# backtracking (never fatal to outer search). Audited directly against `Core.lean` in tests.
SPEC_LOCAL_REFUSALS = HELD_MISMATCH_REFUSALS + (
    "refused: a use of a definition opened where a number is needed",
    "refused: no such value is held",
    "refused: no such use of a definition",
    "refused: a condition that is not true or false",
)


@dataclass(frozen=True)
class Reply:
    """Structured representation of one `odeprove` / `accord-verify-lean` reply."""
    raw: str
    kind: str            # "shown" | "need" | "refused" | "other"
    need_kind: str = ""  # element of NEED_KINDS when kind == "need"
    is_spec_local: bool = False
    is_held_mismatch: bool = False
    lines: tuple = ()
    raw_facts: tuple = ()
    raw_goals: tuple = ()
    sparse_rows: bool = False
    at_pc: int = -1
    at_return: tuple = ()
    ret_at: tuple = ()                  # outer `retSplit` (item, nvars) when the question is inside `showOwn`
    own: int = -1                       # where the innermost `showOwn` case began, if the question is inside one
    beside: tuple = ()                  # rows, each no less than zero where a piece of an array has none of the bytes that were asked about
    case_span: tuple = ()
    thing: tuple = ()
    before: tuple = ()
    count: int = 0
    opened: int = 0
    held: int = 0
    carry_ks: tuple = ()
    same_pairs: tuple = ()
    held_matches: tuple = ()
    held_eqs: tuple = ()
    can_hold: bool = False
    fresh: bool = False                 # `need held` where a value becomes held (`n 1`): first try to hold it
    spec_meta: tuple = ()
    meta_tail: str = ""

    @property
    def is_shown(self):
        return self.kind == "shown"

    @property
    def is_refused(self):
        return self.kind == "refused"

    def is_need(self, what=None):
        return self.kind == "need" and (what is None or self.need_kind == what)


def parse_reply(said):
    """Parse raw `odeprove` / `accord-verify-lean` stdout into a typed `Reply`."""
    if not said:
        return Reply(raw="", kind="other")
    if said.startswith("shown"):
        return Reply(raw=said, kind="shown", lines=tuple(said.split("\n")))
    if said.startswith("refused:"):
        is_local = any(said.startswith(p) for p in SPEC_LOCAL_REFUSALS)
        is_hm = any(said.startswith(p) for p in HELD_MISMATCH_REFUSALS)
        return Reply(raw=said, kind="refused", is_spec_local=is_local, is_held_mismatch=is_hm, lines=tuple(said.split("\n")))
    if not said.startswith("need "):
        return Reply(raw=said, kind="other", lines=tuple(said.split("\n")))
    lines = tuple(said.split("\n"))
    what = lines[0][5:].strip()
    if what not in NEED_KINDS:
        raise SystemExit(f"prove: unknown verifier request `need {what}`:\n{said[:400]}")
    sparse_rows = any(l.startswith(("fs ", "gs ")) for l in lines[1:])
    if sparse_rows:
        raw_facts = tuple(l[3:].strip() for l in lines[1:] if l.startswith("fs "))
        raw_goals = tuple(l[3:].strip() for l in lines[1:] if l.startswith("gs "))
    else:
        raw_facts = tuple(l[2:].strip() for l in lines[1:] if l.startswith("f "))
        raw_goals = tuple(l[2:].strip() for l in lines[1:] if l.startswith("g "))
    at_pc = own = -1
    at_return = ret_at = beside = case_span = thing = before = ()
    count = 0
    opened = 0
    held = 0
    carry_ks = ()
    same_pairs = ()
    held_matches = ()
    held_eqs = ()
    can_hold = False
    fresh = False
    meta_tail = ""
    spec_meta = ()
    for l in lines[1:]:
        if l.startswith("at "):
            try:
                at_pc = int(l.split()[1])
            except (IndexError, ValueError):
                pass
        elif l.startswith('at-return '):
            at_return = tuple(map(int, l.split()[1:]))
        elif l.startswith('own '):
            own = int(l[4:])
        elif l.startswith('ret-at '):
            ret_at = tuple(map(int, l.split()[1:]))
        elif l.startswith('beside '):
            beside += (l[7:],)
        elif l.startswith('case-span '):
            case_span = tuple(map(int, l.split()[1:]))
        elif l.startswith('thing '):
            thing = tuple(map(int, l.split()[1:]))
        elif l.startswith('before '):
            before = tuple(map(int, l.split()[1:]))
        elif l.startswith("c "):
            count = int(l.split()[1])
        elif l.startswith("o "):
            opened = int(l.split()[1])
        elif l.startswith("h "):
            h_val = int(l.split()[1])
            if what == "held":
                can_hold = (h_val == 1)
            else:
                held = h_val
        elif what == "spec" and l.startswith("y"):
            carry_ks = tuple(int(x) for x in l[1:].split())
        elif what == "spec" and l.startswith("p "):
            nums = [int(x) for x in l[2:].split()]
            same_pairs = tuple((nums[i], nums[i + 1]) for i in range(0, len(nums) - 1, 2))
        elif what == "held" and l.startswith("m"):
            held_matches = tuple(int(x) for x in l[1:].split())
        elif what == "held" and l.startswith("e"):
            held_eqs = tuple(int(x) for x in l[1:].split())
        elif what == "held" and l == "n 1":
            fresh = True
        elif what == "held" and l.startswith("wanted ") and ":" not in l:
            can_hold = False                                   # used with numbers alone it is a number: opened, it says which
    if what == "spec":
        spec_meta = tuple(_parse_spec_meta(lines))
        meta_tail = "\n".join(l for l in lines if l.startswith(("m ", "d ")))
    return Reply(
        raw=said,
        kind="need",
        need_kind=what,
        lines=lines,
        raw_facts=raw_facts,
        raw_goals=raw_goals,
        sparse_rows=sparse_rows,
        at_pc=at_pc,
        at_return=at_return,
        ret_at=ret_at,
        own=own,
        beside=beside,
        case_span=case_span,
        thing=thing,
        before=before,
        count=count,
        opened=opened,
        held=held,
        carry_ks=carry_ks,
        same_pairs=same_pairs,
        held_matches=held_matches,
        held_eqs=held_eqs,
        can_hold=can_hold,
        fresh=fresh,
        spec_meta=spec_meta,
        meta_tail=meta_tail,
    )


def stopped_text(symbol, last, runs, why):
    """What the prover says when it stops for having asked the verifier too much. Where the verifier's last word
    is a refusal of the function itself (no `need`, and none of the refusals that only say a guess of the prover
    was wrong), asking more does not get past it, and nothing is said of a budget."""
    first_line = (last or "").splitlines()[0] if last else ""
    if first_line.startswith("refused:"):
        rep = parse_reply(last)
        if rep.is_refused and not rep.is_spec_local:
            return f"prove: no proof of {symbol} found. The verifier's last word:\n{last}"
    unit = 'query' if runs == 1 else 'queries'
    return (f"prove: no proof of {symbol} found (search budget exceeded after {runs} verifier {unit}{why}). "
            f"The verifier's last word:\n{last}")


def _spec_limit(opened, meta):
    # Keep the question on its own line. A bound on the quick search is
    # not a refusal: the full pass can also try calls the quick pass skipped.
    return (f"need spec\nreached {opened} specification definition opens without closing goal"
            + ("\n" + meta if meta else ""))


def _parse_spec_meta(lines):
    """Parse `d <idx> <fn> <in_goal> <has_val> <deg> <is_rec>` rows from `odeprove` `need spec` output."""
    meta = []
    for l in lines:
        if l.startswith("d "):
            parts = l.split()
            if len(parts) >= 7:
                try:
                    meta.append((
                        int(parts[1]),
                        parts[2],
                        int(parts[3]),
                        int(parts[4]),
                        int(parts[5]),
                        int(parts[6]),
                    ))
                except ValueError:
                    pass
    return meta


def _goal_operands(reply):
    """Call indices in operand order, not the larger connected component."""
    for line in reply.lines:
        if line.startswith("m goal "):
            return tuple(map(int, line.split()[4::2]))
    return ()


def _spec_open_hints(lines):
    """Separate nearby values from definitions that cannot forward a call."""
    near, scalar = set(), set()
    for line in lines:
        if line.startswith("d "):
            parts = line.split()
            if len(parts) >= 9 and parts[1].isdecimal():
                idx = int(parts[1])
                if parts[7] == "1":
                    near.add(idx)
                if parts[8] == "0":
                    scalar.add(idx)
    return near, scalar


def _spec_open_order(meta, count, include_interior=True, prefer_chain=False):
    """Structural candidate ordering for `need spec` opens:
    1. Exclude calls with a known `.value` (`has_val == 1`) from the main tiers (`p1`..`p3`),
       keeping up to 2 off-goal non-recursive degree-zero wrapper calls in fallback tier `p4`
       (when `include_interior` is True) so wrapper definitions can still be expanded if needed.
    2. Calls in the goal's connected component (`in_goal == 1`), both frontier (`deg <= 1`)
       and interior (`deg >= 2`, e.g. invariants duplicated across `place` blocks):
       - when `prefer_chain=False` (`opened == 0`), sort frontier calls plus recursive interior
         calls (`p1 + p1b_rec`) by `(is_rec, deg == 0, deg, -idx)` — non-recursive frontier
         first, then connected recursive calls (`deg >= 1`) before isolated degree-zero calls
         (`deg == 0`), tie-breaking lower degree then newest first — and place interior
         non-recursive calls (`p1b_nonrec`) after them within `in_goal`;
       - when `prefer_chain=True` (`opened >= 1`), prefer frontier chain tips (`deg == 1`)
         before degree-zero and interior calls (`p1`, then `p1b_rec`, then `p1b_nonrec`) so
         unrolling a recursive spec proceeds linearly along one chain (`0->1->2->3->4`).
    3. Off-goal frontier calls (`deg <= 1`, `in_goal == 0`), then off-goal interior calls
       (`deg >= 2`, `in_goal == 0`) if `include_interior` is True, then fallback `p4`.
    Falls back to `reversed(range(count))` when call metadata is absent."""
    if not meta:
        return list(reversed(range(count)))
    live = [r for r in meta if r[3] == 0]
    p1 = [r for r in live if r[2] == 1 and r[4] <= 1]
    p1b_rec = [r for r in live if r[2] == 1 and r[4] >= 2 and r[5] == 1] if include_interior else []
    p1b_nonrec = [r for r in live if r[2] == 1 and r[4] >= 2 and r[5] == 0] if include_interior else []
    p2 = [r for r in live if r[2] == 0 and r[4] <= 1]
    p3 = [r for r in live if r[2] == 0 and r[4] >= 2] if include_interior else []
    p4_all = [r for r in meta if r[3] == 1 and r[2] == 0 and r[4] == 0 and r[5] == 0] if include_interior else []
    if prefer_chain:
        key = lambda r: (0 if r[4] == 1 else 1, r[5], -r[0])
        p1.sort(key=key)
        p1b_rec.sort(key=lambda r: (r[4], -r[0]))
        p1b_nonrec.sort(key=lambda r: (r[4], -r[0]))
        in_goal_sorted = p1 + p1b_rec + p1b_nonrec
    else:
        # Non-recursive frontier first, then connected recursive calls (including `deg >= 2`
        # loop invariants duplicated across `place` blocks) before isolated `deg == 0` recursive
        # back-edge calls; interior non-recursive calls (`deg >= 2, is_rec == 0`) stay last
        # within `in_goal` so already-opened non-recursive definitions are not re-opened first.
        in_goal_front = sorted(
            p1 + p1b_rec,
            key=lambda r: (r[5], 0 if r[4] >= 1 else 1, r[4], -r[0]),
        )
        p1b_nonrec.sort(key=lambda r: (r[4], -r[0]))
        in_goal_sorted = in_goal_front + p1b_nonrec
    off_key = (
        (lambda r: (0 if r[4] == 1 else 1, r[5], -r[0]))
        if prefer_chain
        else (lambda r: (r[5], 0 if r[4] == 1 else 1, -r[0]))
    )
    p2.sort(key=off_key)
    p3.sort(key=lambda r: (r[5], -r[0]))
    p4_all.sort(key=lambda r: -r[0])
    p4 = p4_all if not (in_goal_sorted or p2 or p3) else p4_all[:2]
    return [r[0] for r in (in_goal_sorted + p2 + p3 + p4)]


def _comparison(what, facts, d):
    """Answer from the rows or give the cuts for the remaining cases."""
    if what == 'below':
        if refutation(facts + [d]): return 't lt', ()
        if refutation(facts + [negation(d)]): return 't ge', ()
        return None, (d,)
    ge = refutation(facts + [negation(d)])
    if ge and refutation(facts + [negation(-d)]): return 't eq', ()
    if refutation(facts + [d]): return 't lt', ()
    if refutation(facts + [-d]): return 't gt', ()
    if ge: return None, (d - 1,)
    if refutation(facts + [negation(-d)]): return None, (-d - 1,)
    return None, (d, -d)


def _item_ends(proof):
    """Each complete proof item (`Q`/`q`, `t`, `K`/`k`, `clear`) counts as one item."""
    return (i+1 for i, line in enumerate(proof) if line.startswith(('Q ', 'q ', 't ', 'K ', 'k ', 'clear ')))


def _step_depth(proof):
    return sum(1 for _ in _item_ends(proof))


def _repeat_case(last, cases, prefix):
    """Propose the previous return proof with its single opened call
    replaced by the one in the current question. Keep every premise and
    arithmetic step. Only replay can say whether they still apply."""
    if last[:len(cases)] != cases:
        return None
    old = {line for line in last if line.startswith('t open ')}
    new = {line for line in prefix if line.startswith('t open ')}
    if len(old) == len(new) == 1:
        call, = new
        last = [call if line in old else line for line in last]
    if last[len(cases):len(cases)+len(prefix)] == prefix:
        return last
    return None


SAMEBYTE_ELSEWHERE = "refused: a same-byte step names an unknown that is not a byte of this run"
def _answer_spansplit(facts, goals):
    """The splits that help, where the facts say that the reads do share a byte: of the words read before, and last of the word that is read here (`0`)."""
    old, new = [], []
    for v, part, *shared in (goals[k:k + 4] for k in range(0, len(goals), 4)):
        if (v.k, part.k) not in old and all(refutation(facts + [negation(g)]) is not None for g in shared):
            (old if v.k else new).append((v.k, part.k))
    answer = old + sorted(new, key=lambda x: x[1])[:1]
    return [f"t split{part} {v}" for v, part in answer] if answer else ["t nosplit 0"]


def _answer_samebyte(facts, goals):
    """Pick the first `(v_k, o - o'_k)` pair provably equal to 0 under `facts`, or `t newbyte 0`.

    Note: `t newbyte 0` is always sound (creates a fresh byte symbol) though it forfeits
    byte identity when no candidate difference is provably zero.
    """
    for k in range(0, len(goals) - 1, 2):
        v_id = goals[k].k
        diff = goals[k + 1]
        if refutation(facts + [negation(diff)]) and refutation(facts + [negation(-diff)]):
            return f"t samebyte {v_id}"
    return "t newbyte 0"


class SearchCounts(dict):
    """Per-function statistics for tools that never display individual queries."""
    class Attempts(list):
        pass


class SearchAttempt:
    """Observe one search session. Never issue a query or keep a candidate proof.

    Arithmetic work is charged between replies. A caller may backtrack before
    the next request, so the interval need not belong to a single obligation.
    """
    def __init__(self, history):
        self.history = history
        self.started = time.monotonic()
        self.queries = 0
        self.events = None if isinstance(history, SearchCounts.Attempts) else []
        self.work = 0
        self.trim_from = None
        self.limit = None
        self.trim_limit = None

    def charge(self, work):
        if self.events:
            self.events[-1]['units_after'] = work - self.work
        self.work = work

    def answer(self, proof, depth, reply, work):
        self.queries += 1
        if self.events is None:
            return
        self.charge(work)
        last = proof[-1] if proof else 'start'
        if last.startswith(('Q ', 'q ')):
            last = 'arithmetic'
        elif last.startswith(('K ', 'k ')):
            last = proof[-2] if len(proof) > 1 and (proof[-2] == 't split' or proof[-2].startswith('t at ')) else 'k'
        elif last.startswith('clear '):
            last = 'clear'
        first = reply.partition('\n')[0]
        kind = first if first.startswith('need ') or first == 'shown' else 'probe stopped'
        event = dict(items=depth, end=last, reply=kind)
        if kind == 'probe stopped':
            event['reason'] = first.removeprefix('refused: ')
        # Keep one goal, never the potentially large list of context rows.
        goal = re.search(r'(?m)^(?:gs |g |m goal ).+', reply)
        if goal:
            event['goal'] = goal[0]
        self.events.append(event)

    def finish(self, p):
        self.charge(p.solver_work)
        trim = 0 if self.trim_from is None else self.queries - self.trim_from
        row = dict(effort='quick' if p.fast_fail else 'full',
                   elapsed_s=round(time.monotonic() - self.started, 6),
                   queries=self.queries, trim_queries=trim,
                   fact_units=p.fact_work, solver_units=self.work,
                   limit=self.limit, trim_limit=self.trim_limit)
        if self.events is not None:
            row['events'] = self.events
        self.history.append(row)


class Prover:
    """Finds the proof of one function. `head`: the proof's lines before what is to be found (the parts of the
    functions shown before, `for NAME`, the places); `later`: the names of the statement's functions after it."""
    def __init__(self, statement_path, head, out, later=(), budget=None, until=None, trace_exprs=(), instrs=(), reg_list=REGISTERS, wrap_pcs=(), max_lives=None, fast_fail=False, open_new=False, max_churn=None, max_fact_work=None, max_solver_work=None, history=None, has_range_ensures=True):
        self.observer = SearchAttempt(history) if history is not None else None
        self.statement, self.lines, self.out, self.runs, self.later, self.budget = statement_path, head, out, 0, set(later), budget
        self.until = until                  # the time (time.time()) after which the search gives up
        self.max_lives = max_lives          # deterministic branch-split fuel per function (`t live` count)
        self.fast_fail = fast_fail
        self.open_new = open_new            # where a value becomes held: open its definition (else hold it)
        self.saw_fresh = False              # such a value was met
        self.max_churn = max_churn          # backtracking across goals since the deepest prefix
        self.max_fact_work = max_fact_work  # deterministic total fact-inspection work cap across all queries
        self.max_solver_work = max_solver_work  # deterministic total arithmetic solver work cap across all queries
        self.fact_work = 0
        self._solver_work_start = get_solver_work()
        self.max_step_depth = 0
        self.goal_churn = 0
        self.max_seen_churn = 0
        self.spec_budgets = (1, 2, 4, 14) if fast_fail else (1, 2, 5, 14, 20, 30)
        self.split_depth_cap = 3 if fast_fail else 4
        self.split_tries_cap = 16 if fast_fail else 48
        self.session = None                 # the talk with `odeprove`, begun at the first question
        self.last = None
        self.last_proof = []
        self.best_last = None
        self.best_last_proof = []
        self.best_last_in_spec = True
        self.first_inner_arith_fail = None
        self.deepest_proof = []
        self.deepest_said = None
        self.furthest_root = 0
        self.spec_fuel_hit = False
        self.spec_fuel_proof = []
        self.depth_hit = None
        self.held_fallback_left = 2
        self.hold_fallback_left = 16
        self.spec_max_open = 8 if fast_fail else 14
        self.hard_refusal = False
        self.trace_exprs = list(trace_exprs)
        self.instrs = list(instrs)
        self.reg_list = list(reg_list)
        self.wrap_pcs = set(wrap_pcs)
        self.def_calls = {}
        # The functions that give the elements of an array that is promised: in the promise itself, or in the definition that it uses.
        self.promised_elements, made, says = set(), {}, []
        try:
            with open(statement_path, encoding="utf-8") as _sf:
                for _ln in _sf:
                    if _ln.startswith("def ") and "(each (call " in _ln: made[_ln.split()[1]] = set(re.findall(r"\(each \(call ([^\s()]+)", _ln))
                    if _ln.startswith("ensures"): says.append(_ln)
                    if _ln.startswith("def ") and " = " in _ln:
                        _hdr, _body = _ln.strip().split(" = ", 1)
                        _toks = _hdr.split()
                        if len(_toks) >= 3:
                            _dname, _params = _toks[1], _toks[2:]
                            _plast = _params[-1]
                            # Only record constant-index field-projection wrappers (e.g. `out record`
                            # element functions, before or after canonical alpha-renaming) so `t open_held`
                            # never blindly opens ordinary helper definitions like `rd_u32` or `rd_u64`.
                            if f"(bin == (name {_plast}) (num " in _body or f"(name {_plast})" not in _body:
                                self.def_calls[_dname] = set(re.findall(r"\(call\s+([^\s()]+)", _body))
        except OSError:
            pass
        for _ln in says:
            self.promised_elements.update(re.findall(r"\(each \(call ([^\s()]+)", _ln), *(made.get(f, ()) for f in re.findall(r"\(call ([^\s()]+)", _ln)))
        self.tried_clears = set()
        self.saw_undecided_split = False
        self.merged_weighted = False
        self.split_tries = 0
        self.by_value = False               # in a case about where written places lie, an array is not tried by its words
        self.tried_each_cuts = set() if has_range_ensures else None
        self.fast_limit_reasons = set()

    def _try_range_each(self, proof, said, allow_split, split_depth):
        """When universal-index `symEnsureRangeEquiv` stalls (e.g. per-field loop invariants or
        heterogeneous struct postconditions), try switching to `t each` pointwise verification."""
        # Only a written-range `ensures` can reach symEnsureRangeEquiv.
        # Neither a scalar return nor a callee's postcondition qualifies.
        if self.tried_each_cuts is None:
            return None
        for cut in range(len(proof), max(-1, len(proof) - 24), -1):
            if (cut, allow_split) in self.tried_each_cuts:
                continue
            if cut < len(proof) and proof[cut] == "t each":
                break
            if not (cut > 0 and proof[cut - 1].startswith("d ")):
                cand = proof[:cut] + ["t each"]
                ans = parse_reply(self.ask(cand))
                if ans.is_shown or ans.is_need():
                    self.tried_each_cuts.add((cut, allow_split))
                    saved_budgets = self.spec_budgets
                    self.spec_budgets = (1, 2, 4)
                    try:
                        with self.speculative() as ok:
                            done = self._solve_from(cand, ans, allow_split=allow_split,
                                                    split_depth=split_depth)
                            if done is not None:
                                ok[0] = True
                                return done
                    finally:
                        self.spec_budgets = saved_budgets
                    return None
            if cut > 0 and proof[cut - 1] in ("t live", "t dead", "t neq 0", "t split", "t each"):
                break
        return None

    def _before_cut(self, proof, rep):
        """Where `symBefore` of the instruction that asked `rep` ends in `proof`, and the choices known there."""
        if not rep.before:
            return None
        pc, item, *choices = rep.before
        cut = [0, *_item_ends(proof)][item]
        return pc, cut, choices

    def _try_beside(self, proof, rep, goal, facts, allow_split, split_depth, in_spec):
        """An instruction was asked whether its bytes lie in a stretch of memory, and they do not. It is shown before the instruction that they lie
        beside it, as many bytes as it may have: then the verifier passes that stretch by."""
        at = self._before_cut(proof, rep)
        for size in (64, 32, 16, 8, 4, 2, 1) if at is not None else ():
            row = klin.Lin([(n, -c) for n, c in goal.c], -goal.k - size)
            if refutation(facts + [negation(row)]) is None: continue
            cand = proof[:at[1]] + [f"t at {at[0]}", "K " + row_text(dict(row.c), row.k)]
            ans = parse_reply(self.ask(cand))
            if ans.raw == rep.raw: continue
            with self.speculative(restore_diag=True) as ok:
                done = self._solve_from(cand, ans, allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                if done is not None: ok[0] = True
                return done
        return None

    def _try_alike(self, proof, rep, goal, facts, allow_split, split_depth, in_spec):
        """In a case two places of an array may be one place, and what was read there before has two unknowns. Say of as few of them as will do that they
        are one number, if the goal then follows."""
        found = [(item, parse_row(row, True)) for item, row in self.session.alike(proof)]
        def enough(those):
            return refutation(facts + [x for _, r in those for x in (r, klin.Lin([(v, -a) for v, a in r.c], -r.k))] + [negation(goal)]) is not None
        if not found or not enough(found): return None
        for x in list(found):
            fewer = [y for y in found if y is not x]
            if enough(fewer): found = fewer
        cand = proof[:[0, *_item_ends(proof)][found[0][0]]] + [line for _, r in found for line in ('t alike', 'K ' + row_text(dict(r.c), r.k))]
        ans = parse_reply(self.ask(cand))
        if not ans.is_need() and not ans.is_shown: return None
        with self.speculative(restore_diag=True) as ok:
            done = self._solve_from(cand, ans, allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
            ok[0] = done is not None
            return done

    def _try_choices(self, proof, rep, goal, allow_split, split_depth, in_spec):
        """Take apart one of the choices known where `rep` began, newest first (`t either k`), or show `goal` before the instruction."""
        cuts = [0, *_item_ends(proof)]
        if rep.thing:
            item, *choices = rep.thing
            at, row, close = cuts[item], (), False
        elif goal is not None and len(rep.before) > 2:
            pc, item, *choices = rep.before
            at, row, close = cuts[item], (f"t at {pc}", "K " + row_text(dict(goal.c), goal.k)), True
        else:
            return None
        for k in reversed(choices):
            base = proof[:at] + [*row, f"t either {k}"]
            for cand in ((base + ["t done", "t done"], base) if close else (base,)):
                ans = parse_reply(self.ask(cand))
                if ans.raw != rep.raw and (ans.is_shown or ans.is_need()):
                    with self.speculative(restore_diag=True) as ok:
                        done = self._solve_from(cand, ans, allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                        if done is not None:
                            ok[0] = True
                            return done
        return None

    def _try_return_split(self, proof, question, rows, allow_split, split_depth, in_spec, only_at=None, before=None):
        """Try one pending question at the return. A three-way comparison
        of d with zero uses d ≥ 0, then -d ≥ 0 in its first arm. That gives
        the verifier the equal, greater and less cases, in order. Charge both
        records; do not spend a search choice rediscovering the second row.
        """
        cases = [line for r in rows for line in ('t split', 'K ' + row_text(dict(r.c), r.k))]
        if question.at_return:
            # Cases on a previous return are siblings, not ancestors. A
            # local introduced by the specification is not in scope here.
            split_depth = 0
            item, nvars = question.at_return
            if any(int(v[1:]) >= nvars for row in rows for v, _ in row.c):
                return None
            ends = [0, *_item_ends(proof)]
            cut = ends[item]
            # This return may already have reached the current unfolding
            # limit. Deepen that proof before splitting on a comparison
            # from a different opening. The case pass may still try it.
            pending = self.spec_fuel_proof
            if not allow_split and len(pending) > cut and pending[:cut] == proof[:cut]:
                self.saw_undecided_split = True
                return None
            if self.merged_weighted:
                raise NeedSign
            if question.case_span:
                lo, hi = question.case_span
                copy = _repeat_case(proof[ends[lo]:ends[hi]], cases, proof[cut:])
                if copy:
                    trial = proof[:cut] + copy
                    reply = parse_reply(self.ask(trial))
                    # The entire copy must close this return, not just
                    # advance a question inside its first arm.
                    if reply.is_shown or reply.case_span == (item, item + hi - lo):
                        return self._solve_from(trial, reply, allow_split, 0, False)
            # The driver located the obligation. There is no reason to
            # try opening every other equation before this case.
            allow_split = True
        self.saw_undecided_split = True
        if allow_split and split_depth < self.split_depth_cap and self.split_tries + len(rows) <= self.split_tries_cap:
            # The very next record can already be at the return boundary,
            # including immediately after a branch with no arithmetic proof.
            # An r...s...q proof occupies one item no matter how many
            # rows it took. Its interior has no possible insertion point.
            if only_at is not None:
                positions = [only_at]
            elif question.at_return:
                positions = [cut]
            else:
                positions = (i for i in reversed([0, *_item_ends(proof)])
                             if (before is None or i < before) and (i == len(proof) or not proof[i].startswith(('K ', 'k '))))
            for cut in itertools.islice(positions, 96):
                cand = proof[:cut] + cases
                ans = parse_reply(self.ask(cand))
                if ans.is_refused and "split row references an unknown variable" in ans.raw:
                    break
                if ans.raw != question.raw and (ans.is_shown or ans.is_need()):
                    self.split_tries += len(rows)
                    with self.speculative() as ok:
                        done = self._solve_from(cand, ans, allow_split=allow_split,
                                                split_depth=split_depth + 1, in_spec=in_spec)
                        if done is not None:
                            ok[0] = True
                            return done
                    break
                if cut > 0 and proof[cut - 1] in ("t live", "t dead", "t neq 0"):
                    break
        elif allow_split and self.fast_fail:
            self.fast_limit_reasons.add(f"case-split limit (depth {self.split_depth_cap}, tries {self.split_tries_cap})")
        return None

    def _note_inner_arith_fail(self, nxt_rep, p_try, first_hold_prefix):
        if first_hold_prefix is None and (
            self.first_inner_arith_fail is None
            or self.first_inner_arith_fail[0] < self.furthest_root
        ):
            self.first_inner_arith_fail = (self.furthest_root, nxt_rep.raw, list(p_try))

    def close(self):
        if self.observer is not None:
            self.observer.finish(self)
            self.observer = None
        if self.session is not None: self.session.close(); self.session = None

    def __del__(self): self.close()

    @contextlib.contextmanager
    def speculative(self, restore_diag=False, fallback_last=None, fallback_proof=None, merge=False):
        """Scope mutable search state across a speculative backtracking branch.
        Restores `furthest_root` and `hard_refusal` (and optionally diagnostic snapshots)
        unless the caller sets `committed[0] = True` after finding a complete proof."""
        saved_furthest = self.furthest_root
        saved_hard = self.hard_refusal
        saved_last = (
            self.last, self.last_proof, self.best_last, self.best_last_proof,
            self.best_last_in_spec, self.deepest_said, self.deepest_proof,
        )
        saved_merge = self.merged_weighted
        self.merged_weighted = saved_merge or merge
        committed = [False]
        left = False                                     # by an exception: what it says of the search so far is for who catches it
        try:
            yield committed
        except NeedSign:
            if not merge:
                left = True
                raise
        except BaseException:
            left = True
            raise
        finally:
            self.merged_weighted = saved_merge
            if not committed[0]:
                self.furthest_root = saved_furthest
                self.hard_refusal = saved_hard
                if restore_diag and not left:
                    b_last, b_proof, b_best, b_best_p, b_in_spec, b_deep, b_deep_p = saved_last
                    fb_proof = fallback_proof if fallback_proof is not None else []
                    self.last, self.last_proof = (b_last, b_proof) if b_last else (fallback_last or "", fb_proof)
                    self.best_last, self.best_last_proof = (b_best, b_best_p) if b_best else (fallback_last, fb_proof)
                    self.best_last_in_spec = b_in_spec
                    self.deepest_said, self.deepest_proof = b_deep, b_deep_p

    def finished(self, said):
        """The verifier has no more to ask of this function: all is shown, or it speaks of a later function."""
        if said.startswith("shown"): return True
        m = re.search(r"^in (\S+)$", said, re.M)
        return bool(m) and m.group(1) in self.later

    @property
    def solver_work(self):
        return get_solver_work() - self._solver_work_start

    def give_up(self, reason):
        if self.observer is not None:
            label = reason if isinstance(reason, str) else 'query budget'
            if self.observer.trim_from is None:
                self.observer.limit = label
            else:
                self.observer.trim_limit = label
        raise GaveUp(reason)

    def ask(self, proof):
        if self.budget is not None and self.runs >= self.budget: self.give_up(self.runs)
        if self.until is not None and time.time() > self.until: self.give_up('caller deadline')
        if self.max_solver_work is not None and self.solver_work >= self.max_solver_work:
            prefix = "fast-fail: " if self.fast_fail else ""
            self.give_up(f"{prefix}{self.solver_work} arithmetic solver steps")
        step_depth = _step_depth(proof)
        if step_depth > self.max_step_depth:
            self.max_step_depth = step_depth
            self.goal_churn = 0
        else:
            self.goal_churn += 1
            if self.goal_churn > self.max_seen_churn:
                self.max_seen_churn = self.goal_churn
            if self.max_churn is not None and self.goal_churn >= self.max_churn:
                prefix = "fast-fail: " if self.fast_fail else ""
                unit = 'step' if self.goal_churn == 1 else 'steps'
                self.give_up(f"{prefix}{self.goal_churn} search {unit} without a new proof-depth maximum")
        self.runs += 1
        # `odeprove` says what the verifier would say, and goes only through the lines that are new (session.py)
        if self.session is None:
            names = [l.split()[1] for l in self.lines if l.split()[:1] == ["for"]]
            if not names: raise SystemExit("prove: the lines before the proof name no function (`for NAME`)")
            self.session = session.Session(self.statement, self.lines, names[-1], only=True, with_pc=True)
        ans = self.session.ask(proof)
        # Prefer actionable `need ` obligations as the deepest failure point; never let a
        # rejected speculative probe (`t split`, `t next`, `t carry`, ...) overwrite a recorded
        # `need ` with a probe-tag refusal such as `refused: lt or ge is expected` or abort
        # Pass 2. Preserve an initial depth-0 `refused:` only if no `need ` has been seen yet.
        if ans.startswith("need ") and (
            self.deepest_said is None
            or not self.deepest_said.startswith("need ")
            or len(proof) >= len(self.deepest_proof)
        ):
            self.deepest_proof = list(proof)
            self.deepest_said = ans
        elif self.deepest_said is None and ans.startswith("refused:"):
            self.deepest_proof = list(proof)
            self.deepest_said = ans
        self.fact_work += ans.count("\nfs ") + ans.count("\nf ") + 1
        if self.observer is not None:
            self.observer.answer(proof, step_depth, ans, self.solver_work)
        if self.max_fact_work is not None and self.fact_work >= self.max_fact_work:
            prefix = "fast-fail: " if self.fast_fail else ""
            self.give_up(f"{prefix}{self.fact_work} fact-inspection work steps")
        return ans

    def note(self, proof, said):
        if os.environ.get("PROVE_TRACE"): print(f"-- after {len(proof)} lines ({[l for l in proof if l.startswith('t ')][-6:]}): {said if os.environ['PROVE_TRACE'] == '2' else said.splitlines()[0]}", file=sys.stderr)

    def fail(self, proof, said, force=False, in_spec=False):
        """Record a branch failure, preserving the furthest partial proof reached across backtracking.
        Downstream failures outside a speculative `need spec` retry (`in_spec=False`) always take
        priority over dead-end failures inside an open `need spec` backtrack (`in_spec=True`)."""
        self.last = said
        self.last_proof = proof
        better = (not in_spec, len(proof)) >= (not self.best_last_in_spec, len(self.best_last_proof))
        if force or self.best_last is None or better:
            self.best_last = said
            self.best_last_proof = proof
            self.best_last_in_spec = in_spec
        self.note(proof, said)

    def clear_candidates(self, fail_pc, said):
        """Candidate (clear_pc, reg, expr) steps right at or just before `fail_pc`."""
        by_pc = {pc: (idx, nxt, op, regs) for idx, (pc, nxt, op, regs) in enumerate(self.instrs)}
        cands = []
        if fail_pc in by_pc:
            idx, _, op, regs = by_pc[fail_pc]
            # Try fail_pc itself (for memory reads, calls, returns) and up to 3 preceding instructions
            # (for jumps whose flags were set by a preceding test/cmp/subs).
            window = []
            for step in range(4):
                if idx - step < 0: break
                pc_i, _, op_i, regs_i = self.instrs[idx - step]
                rs = list(regs_i)
                if step == 0 and ("return" in said or op_i in ("ret", "ret_link")) and self.reg_list[0] not in rs:
                    rs.insert(0, self.reg_list[0])
                if step == 0 and "call" in said:
                    for r in self.reg_list[:6]:
                        if r not in rs: rs.append(r)
                for r in rs:
                    if r in ("rsp", "sp"): continue
                    window.append((pc_i, r))
            for pc_i, r in window:
                for expr in self.trace_exprs:
                    cands.append((pc_i, r, expr))
        return cands

    def _drain_need_same(self, trial, rep, allow_full=False):
        """Try each argument equality once before committing to a call match."""
        cur_p = trial
        cur_r = rep
        while cur_r.is_need("same"):
            # Fast-reject pure negative constant goals (e.g. `gs -1` from mismatched literal args)
            # without parsing hundreds of facts or deferring to slow `quick=False` Farkas search.
            sg = [parse_row(s, cur_r.sparse_rows) for s in cur_r.raw_goals]
            if not sg[0].c and sg[0].k < 0:
                return None
            sf = [parse_row(s, cur_r.sparse_rows) for s in cur_r.raw_facts]
            rp = refutation(sf + [negation(sg[0])], quick=True)
            if rp is None and allow_full:
                rp = refutation(sf + [negation(sg[0])], quick=False)
            if rp is None:
                return None
            cur_p = cur_p + proof_text(rp)
            cur_r = parse_reply(self.ask(cur_p))
        if cur_r.is_refused and "at the " not in cur_r.raw:
            return None
        return cur_p, cur_r

    def _try_alias_chain(self, proof, rep, idx):
        """Connect a composition to the calls the implementation already made.

        Follow the goal while each open introduces one call and no new
        values. Resolve its arguments with held calls. When intermediate
        helpers use a different definition for the same operation, expose
        the body of each held wrapper once. Never split a branch here.
        """
        path, nxt = proof, rep
        exposed = False
        for _ in range(self.spec_max_open):
            if idx >= len(nxt.spec_meta) or nxt.spec_meta[idx][5]:
                break
            before, state = path, nxt
            path = before + [f"t open {idx}"]
            nxt = parse_reply(self.ask(path))
            if nxt.is_need("held") and not nxt.held_matches and not exposed:
                exposed = True
                old = _goal_operands(state)
                expanded, state = self._expose_aliases(before, state)
                if expanded is not before:
                    # callsOf visits facts in insertion order, then the goal.
                    # Only the latter can move. Follow the same operand, even
                    # when the old index now denotes the other side of `same`.
                    if idx in old:
                        new = _goal_operands(state)
                        if len(new) != len(old):
                            return None
                        idx = new[old.index(idx)]
                    path = expanded + [f"t open {idx}"]
                    nxt = parse_reply(self.ask(path))
            opens = 0
            for _ in range(64):
                if not nxt.is_need("held"):
                    break
                match = next(self._iter_held_matches(path, nxt.held_matches), None)
                if match is not None:
                    path, nxt = match
                    opens = 0
                elif exposed and not nxt.can_hold and opens < 2:
                    path = path + ["t open"]
                    nxt = parse_reply(self.ask(path))
                    opens += 1
                else:
                    return None
            if self.finished(nxt.raw):
                return path, nxt
            if not nxt.is_need("spec"):
                break
            if nxt.carry_ks:
                return path, nxt
            if nxt.count != state.count + 1 or nxt.held != state.held:
                break
            idx = state.count
        return None

    def _expose_aliases(self, path, rep):
        """Try each held wrapper once, keeping only new call equalities."""
        _, scalar = _spec_open_hints(rep.lines)
        fringe = [i for i, _, goal, hv, deg, rec in reversed(rep.spec_meta)
                  if hv and not (goal or deg or rec) and i not in scalar]
        if not fringe:
            # A held element may already point to a wrapper. In that case
            # open the far end of the equality, not the same element again.
            fringe = [i for i, _, goal, hv, deg, rec in reversed(rep.spec_meta)
                      if not (goal or hv or rec) and deg == 1 and i not in scalar]
        for i in fringe[:16]:
            trial = path + [f"t open {i}"]
            r = parse_reply(self.ask(trial))
            for _ in range(16):
                if not r.is_need("held") or r.held_matches:
                    break
                trial = trial + ["t open"]
                r = parse_reply(self.ask(trial))
            if (r.is_need("spec") and r.count > rep.count and i < len(r.spec_meta)
                    and r.spec_meta[i][4] > rep.spec_meta[i][4]):
                path, rep = trial, r
        return path, rep

    def _samebyte(self, path, facts, goals):
        """`path` with the answer to `need samebyte`. A read of a byte before the one that asks may have taken a byte of its own where the proof
        ended (it had nothing to ask); with the answer there it would take that instead: each such read is given `t newbyte 0`. Each look is a
        question of the prover's budget, and each `t newbyte 0` goes to one more of the reads before, so the loop ends."""
        answer = _answer_samebyte(facts, goals)
        while answer != "t newbyte 0" and self.ask(path + [answer]).startswith(SAMEBYTE_ELSEWHERE):
            path = path + ["t newbyte 0"]
        return path + [answer]

    def _iter_held_matches(self, prefix, held_ks):
        """Try held calls in the order supplied by the verifier."""
        for k in held_ks:
            trial = prefix + [f"t held {k}"]
            res = self._drain_need_same(trial, parse_reply(self.ask(trial)))
            if res is not None:
                yield res

    def solve(self, proof, allow_split=False, split_depth=0, in_spec=False):
        """The proof extended until the verifier says shown; None if this way does not get there."""
        return self._solve_from(proof, parse_reply(self.ask(proof)), allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)

    def _solve_from(self, proof, next_rep, allow_split=False, split_depth=0, in_spec=False):
        """Continue proof search from `(proof, next_rep)` where `next_rep` is the verifier's Reply for `proof`."""
        last_entail_pc = None
        last_entail_pos = None
        def _batch_ints(tag, fallback):
            bm = re.search(rf"^{tag} ([0-9 -]+)$", said, re.M)
            raw = [int(x) for x in bm.group(1).split()] if bm else [fallback]
            return list(dict.fromkeys(raw))
        while True:
            if next_rep is not None:
                rep, next_rep = next_rep, None
            else:
                rep = parse_reply(self.ask(proof))
            said = rep.raw
            if rep.is_shown or self.finished(said): return proof
            m = re.search(r"at the (?:join )?place (\d+) register (\d+) (?:does not hold|depends on a value not in scope)", said)
            if m:
                self.last_proof = list(proof)
                raise Unkept(int(m.group(1)), _batch_ints("all-unkept", int(m.group(2))))
            m = re.search(r"at the (?:join )?place (\d+) (?:stack slot -?\d+ (?:does not hold|depends on a value not in scope)|a local buffer may depend).*\nall-unkept-frame (-?\d+)", said)
            if m:
                self.last_proof = list(proof)
                raise UnkeptFrame(int(m.group(1)), _batch_ints("all-unkept-frame", int(m.group(2))))
            m = re.search(r"at the (?:join )?place (\d+) vector register (\d+) (?:does not hold|depends on a value not in scope|is not initialized)", said)
            if m:
                self.last_proof = list(proof)
                raise UnkeptVec(int(m.group(1)), _batch_ints("all-unkept-vec", int(m.group(2))))
            m = re.search(r"at the (?:join )?place (\d+) the table of words changed across arrivals", said)
            if m:
                self.last_proof = list(proof)
                raise UnkeptVec(int(m.group(1)), _batch_ints("all-unkept-vec", -1))
            m = re.search(r"at the (?:join )?place (\d+) an output written before the (?:join )?place was modified\nall-changed (.+)", said)
            if m:
                self.last = said; self.last_proof = list(proof)
                raise DropArray(int(m.group(1)), m.group(2).split())
            m = re.search(r"for `result depends on`:.*at the (?:join )?place (\d+) register (\d+) may depend on values kept out of the trace", said)
            if m: raise MarkedResult(int(m.group(1)), _batch_ints("all-marked", int(m.group(2))))
            m = re.search(r"at the (?:join )?place (\d+) register (\d+) may depend on values kept out of the trace", said)
            if m: raise Marked(int(m.group(1)), _batch_ints("all-marked", int(m.group(2))))
            m = re.search(r"for `result depends on`:.*at the (?:join )?place (\d+) stack slot (-?\d+) may depend on values kept out of the trace", said)
            if m: raise MarkedFrameResult(int(m.group(1)), _batch_ints("all-marked-frame", int(m.group(2))))
            m = re.search(r"at the (?:join )?place (\d+) stack slot (-?\d+) may depend on values kept out of the trace", said)
            if m: raise MarkedFrame(int(m.group(1)), _batch_ints("all-marked-frame", int(m.group(2))))
            m = re.search(r"at the (?:join )?place (\d+) what `(\S+)` holds may depend on values kept out of the trace", said)
            if m: raise DropQuiet(int(m.group(1)), m.group(2))
            if "a path returns to it" in said:
                self.last = said; self.last_proof = proof
                raise NoPlace(self.last)
            if not rep.is_need():
                if "kept out of the trace" in said and self.trace_exprs and "trace-clear" not in said:
                    write_records(self.out, encode_proof_lines(self.lines + proof))
                    fail_pc, _, _ = locate(self.statement, self.out)
                    if fail_pc is not None:
                        with self.speculative(restore_diag=True, fallback_last=said, fallback_proof=proof) as ok:
                            last = len(proof)           # the clears at the end of the proof: one of them again would change nothing
                            while last and proof[last - 1].startswith("clear "): last -= 1
                            for clear_pc, reg, expr in self.clear_candidates(fail_pc, said):
                                key = (len(proof), clear_pc, reg, expr)
                                if key in self.tried_clears or f"clear {clear_pc} {reg} {expr}" in proof[last:]: continue
                                self.tried_clears.add(key)
                                with self.speculative() as ok_c:
                                    done = self.solve(proof + [f"clear {clear_pc} {reg} {expr}"], allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                                    if done is not None:
                                        ok_c[0] = True
                                        ok[0] = True
                                        return done
                        return None
                if in_spec and said.startswith("refused: definitions opened one inside another, too many deep"):
                    if self.depth_hit is None:
                        self.depth_hit = (proof, said)
                    return None
                if not rep.is_spec_local:
                    self.hard_refusal = True
                    self.fail(proof, said, force=True, in_spec=False)
                else:
                    self.last = said; self.last_proof = proof; self.note(proof, said)
                return None
            lines = rep.lines
            what = rep.need_kind
            if what in ("branch", "branch_neq", "shift", "know"):
                in_spec = False
            if what != "entail":
                last_entail_pc = None
                last_entail_pos = None
            raw_facts = list(rep.raw_facts)
            raw_goals = list(rep.raw_goals)
            facts = [parse_row(s, rep.sparse_rows) for s in raw_facts]
            goals = [parse_row(s, rep.sparse_rows) for s in raw_goals]
            if what in ("entail", "same"):                  # (same: are two uses of a definition of the same things)
                fail_pc = rep.at_pc if (what == "entail" and self.wrap_pcs and rep.at_pc >= 0) else None
                at_wrap = what == "entail" and fail_pc is not None and fail_pc in self.wrap_pcs
                if at_wrap:
                    bad_wrap = ("is expected", "proof ended", "not read")
                    trial = proof + ["t wrap"]
                    answer = parse_reply(self.ask(trial))
                    if answer.raw != said and not (answer.is_refused and any(b in answer.raw for b in bad_wrap)):
                        proof, next_rep = trial, answer
                        last_entail_pc = last_entail_pos = None
                        continue
                p = refutation(facts + [negation(goals[0])], quick=what == "same")
                if p is None and what == "same":
                    p = refutation(facts + [negation(goals[0])], quick=False)
                if p is None:
                    if what == "entail" and self.wrap_pcs:
                        if fail_pc is None:
                            write_records(self.out, encode_proof_lines(self.lines + proof))
                            fail_pc, _, _ = locate(self.statement, self.out)
                        if fail_pc is not None and fail_pc in self.wrap_pcs:
                            # If we proved the lower bound here before finding that the
                            # upper bound fails, also try the wrap before that proof.
                            prefixes = [proof]
                            if last_entail_pc == fail_pc and last_entail_pos is not None:
                                prefixes.append(proof[:last_entail_pos])
                            bad_wrap = ("is expected", "proof ended", "not read")
                            for prefix in prefixes:
                                trial = prefix + ["t wrap"]
                                answer = parse_reply(self.ask(trial))
                                if answer.raw != said and not (answer.is_refused and any(b in answer.raw for b in bad_wrap)):
                                    proof, next_rep = trial, answer
                                    last_entail_pc = last_entail_pos = None
                                    break
                            if next_rep is not None:
                                continue
                    done_c = self._try_beside(proof, rep, goals[0], facts, allow_split, split_depth, in_spec) if what == "entail" else None
                    if done_c is None and what == "entail": done_c = self._try_alike(proof, rep, goals[0], facts, allow_split, split_depth, in_spec)
                    if done_c is None:
                        done_c = self._try_choices(proof, rep, goals[0] if what == "entail" else None, allow_split, split_depth, in_spec)
                    by_value, self.by_value = self.by_value, True
                    try:
                        for row in rep.beside:                   # (two places of an array that were written, and which comes first is not known: one case for each)
                            if done_c is None: done_c = self._try_return_split(proof, rep, [parse_row(row, True)], True, split_depth, in_spec)
                    finally: self.by_value = by_value
                    if done_c is not None:
                        return done_c
                    self.fail(proof, said, in_spec=in_spec); return None
                if what == "entail" and fail_pc is not None and fail_pc in self.wrap_pcs:
                    last_entail_pc = fail_pc
                    last_entail_pos = len(proof)
                else:
                    last_entail_pc = None
                    last_entail_pos = None
                proof = proof + proof_text(p)
                if not in_spec:
                    split_depth = 0
            elif what == "branch":
                p = refutation(facts, 0)                       # (the newest fact is first)
                if p is None and len(rep.before) > 2 and facts:
                    done_c = self._try_choices(proof, rep, negation(facts[0]), allow_split, split_depth, in_spec)
                    if done_c is not None:
                        return done_c
                if p is None:
                    # Guard against a loop with no place spinning `t live` forever (REVIEW item 4):
                    lives = proof.count("t live")
                    if lives >= 80 and lives % 40 == 0:
                        write_records(self.out, encode_proof_lines(self.lines + proof))
                        pc, _, msg = locate(self.statement, self.out)
                        if pc is not None and "with no place" in msg:
                            self.last = f"at +{pc}\n{msg}"; self.last_proof = proof
                            raise NoPlace(self.last)
                    if self.max_lives is not None and lives >= self.max_lives:
                        self.fail(proof, said)
                        prefix = "fast-fail: " if self.fast_fail else ""
                        self.give_up(f"{prefix}{lives} live branch splits")
                    proof = proof + ["t live"]
                else:
                    proof = proof + ["t dead"] + proof_text(p)
            elif what == "branch_neq":
                # False branch of `equal a b`: `goals[0]` is `primNeqRow (a - b)`.
                # If `a > b` or `a < b` is already impossible (e.g. `i <= n` or `x >= 0`), take the
                # stronger inequality branch (`a < b` or `a > b`); otherwise emit `t neq 0` to keep
                # ONE symbolic state recording `a != b` instead of splitting into 2^N paths!
                def _tighten_lin(row):
                    g = 0
                    for _, a in row.c:
                        g = gcd(g, abs(a))
                        if g == 1:
                            return row
                    if g > 1:
                        return klin.Lin([(n, a // g) for n, a in row.c], row.k // g)
                    return row
                d_row = goals[0]
                gt_lin = _tighten_lin(klin.Lin(d_row.c, d_row.k - 1))
                lt_lin = _tighten_lin(klin.Lin([(n, -a) for n, a in d_row.c], -d_row.k - 1))
                p_gt = refutation([gt_lin] + facts, 0) if gt_lin.c else None
                if p_gt is not None:
                    proof = proof + ["t dead"] + proof_text(p_gt)
                elif lt_lin.c and refutation([lt_lin] + facts, 0) is not None:
                    proof = proof + ["t live"]
                elif not gt_lin.c or not lt_lin.c:
                    proof = proof + ["t neq 0"]
                else:
                    # A later comparison with the whole value can use the
                    # single fact a != b. A proof about individual fields
                    # needs inequalities instead. Try the merged state, but
                    # restore the signs before splitting on a field.
                    weighted = any(abs(c) > 1 for _, c in d_row.c)
                    with self.speculative(restore_diag=True, merge=weighted) as ok:
                        done = self.solve(proof + ['t neq 0'], allow_split=allow_split,
                                          split_depth=split_depth, in_spec=in_spec)
                        if done is not None:
                            ok[0] = True
                            return done
                    proof = proof + ['t live']
            elif what in ('below', 'compare'):
                answer, cuts = _comparison(what, facts, goals[0])
                if answer:
                    proof = proof + [answer]
                else:
                    done_c = self._try_choices(proof, rep, None, allow_split, split_depth, in_spec)
                    if done_c is not None:
                        return done_c
                    ends = [0, *_item_ends(proof)]
                    own_cut = ends[rep.own] if rep.own >= 0 else None
                    if rep.ret_at:
                        r_item, r_nvars = rep.ret_at
                        done_split = (self._try_return_split(proof, rep, cuts, allow_split, split_depth, in_spec, only_at=ends[r_item])
                                      if all(int(v[1:]) < r_nvars for row in cuts for v, _ in row.c) else None)
                    else:
                        done_split = self._try_return_split(proof, rep, cuts, allow_split, split_depth, in_spec, before=own_cut)
                    if done_split is not None:
                        return done_split
                    if not in_spec or (own_cut is not None and allow_split):
                        done_each = self._try_range_each(proof, said, allow_split, split_depth)
                        if done_each is not None:
                            return done_each
                    if own_cut is not None:
                        done_own = self._try_return_split(proof, rep, cuts, allow_split, split_depth, in_spec, only_at=own_cut)
                        if done_own is not None:
                            return done_own
                    self.fail(proof, said, in_spec=in_spec)
                    return None
            elif what == "know":                               # rows of which one may be worth giving here: the first that has a proof
                at_call = self._before_cut(proof, rep)
                at_call_fail = None
                for g, raw_g in zip(goals, raw_goals):
                    if not g.c or any(f.c == g.c and f.k <= g.k for f in facts): continue        # (a fact says it at once)
                    if refutation(facts + [negation(g)]) is None and not (rep.thing or len(rep.before) > 2): continue
                    dense_row = row_text(dict(g.c), g.k)
                    if at_call is not None:
                        pc, cut, _ = at_call
                        cand = proof[:cut] + [f"t at {pc}", "K " + dense_row]
                        ans_rep = parse_reply(self.ask(cand))
                        if ans_rep.is_need("entail"):
                            with self.speculative(restore_diag=True) as ok:
                                done = self._solve_from(cand + proof[cut:], None, allow_split=allow_split, split_depth=split_depth, in_spec=in_spec) if cut < len(proof) else None
                                if done is None:
                                    done = self._solve_from(cand, ans_rep, allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                                if done is not None:
                                    ok[0] = True
                                    return done
                                if self.best_last is not None:
                                    at_call_fail = (self.best_last_proof, self.best_last, self.best_last_in_spec)
                                elif at_call_fail is None:
                                    at_call_fail = (cand, ans_rep.raw, in_spec)
                        continue
                    # Before an `ensures`: `t next` passes any earlier point that takes rows and lacks nothing.
                    for passed in range(9):
                        trial = proof + ["t next"] * passed + ["K " + dense_row]
                        ans_rep = parse_reply(self.ask(trial))
                        if ans_rep.is_need("entail") and raw_g in ans_rep.raw_goals and ans_rep.raw_facts == rep.raw_facts:
                            proof, next_rep = trial, ans_rep
                            break
                    if next_rep is not None:
                        break
                if next_rep is None:                           # none has: each can be a case of its own; or it is shown without (the bytes one by one)
                    if at_call_fail is not None:
                        self.fail(at_call_fail[0], at_call_fail[1], in_spec=at_call_fail[2])
                        return None
                    done = None if at_call is not None else self._try_return_split(proof, rep, goals[:1], allow_split, split_depth, in_spec)
                    if done is None: done = self.solve(proof + ["t next"], allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                    if done is None: self.fail(proof, said)
                    return done
            elif what in ("words", "value"):                   # is an array worth knowing by its words here? (`Advice.words`)
                proof = proof + ["t " + what]
            elif what == "either":                             # a promise that its words may show, or its value; parts of an array to be known by the one or the other
                if not self.by_value:
                    with self.speculative(restore_diag=True) as ok:
                        done = self.solve(proof + ["t words"], allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                        if done is not None:
                            ok[0] = True
                            return done
                proof = proof + ["t value"]
            elif what == "samebyte":                           # pairs (v_k, o - o'_k): unify readByte with an already-read byte at equal offset
                proof = self._samebyte(proof, facts, goals)
            elif what == "spansplit":                          # tuples (v_k, w_sub, g1, g2): partition overlapping multi-byte spans
                proof = proof + _answer_spansplit(facts, goals)
            elif what == "shift":                              # a shift to the left: is the number shown to lose no bit, or is only its low part kept
                proof = proof + (["t exact"] if refutation(facts + [negation(goals[0])]) else ["t wrap"])
            elif what == "mut_match":                          # mutable byte-list call: try congruence (`t held 0`), else unfold (`t open 0`)
                with self.speculative(restore_diag=True) as ok:
                    done = self.solve(proof + ["t held 0"], allow_split=allow_split,
                                      split_depth=split_depth, in_spec=in_spec)
                    if done is not None:
                        ok[0] = True
                        return done
                proof = proof + ["t open 0"]
            elif what == "disj":                               # `a || b`: one of the two, or cases of the first comparison in it that is not decided here
                for arm in ("t left", "t right"):
                    with self.speculative(restore_diag=True) as ok:
                        done = self.solve(proof + [arm], allow_split=allow_split,
                                          split_depth=split_depth, in_spec=in_spec)
                        if done is not None:
                            ok[0] = True
                            return done
                for k in range(rep.count):
                    cases = proof + [f"t cases {k}"]
                    ans = parse_reply(self.ask(cases))
                    if ans.is_refused:                         # (an order has one row, an equation of numbers two, and one with a definition none)
                        continue
                    if ans.is_need("disj"):
                        row, *facts = (parse_row(f, ans.sparse_rows) for f in ans.raw_facts)
                        if refutation(facts + [row]) is not None or refutation(facts + [negation(row)]) is not None: continue
                    with self.speculative(restore_diag=True) as ok:
                        done = self._solve_from(cases, ans, allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                        if done is not None:
                            ok[0] = True
                            return done
                    break
                done_c = self._try_choices(proof, rep, None, allow_split, split_depth, in_spec)
                if done_c is not None:
                    return done_c
                self.fail(proof, said, in_spec=in_spec)
                return None
            elif what == "spec":
                count, opened, held = rep.count, rep.opened, rep.held
                start_len = len(proof)
                if opened == 0:
                    in_spec = False
                    if start_len > self.furthest_root:
                        self.furthest_root = start_len
                    self.spec_fuel_hit = False
                    self.depth_hit = None
                before, before_proof = self.last, self.last_proof
                spec_meta = list(rep.spec_meta)
                deg_by_idx = {idx: deg for idx, _fn, _ig, _hv, deg, _ir in spec_meta}
                # First try exact congruence (`t same (i * 256 + j)`) on same-function call pairs
                # reported by `p ...` whose arguments are provably equal.
                # At `opened == 0`, require at least one endpoint in the current goal so leftover
                # pairs from an earlier multi-field `ensures` clause do not bump `opened` to 1 and
                # bypass the deterministic `opened == 0` wrapper collapse below.
                if rep.same_pairs:
                    pairs = list(rep.same_pairs)
                    hv_by_idx = {idx: hv for idx, _fn, _ig, hv, _deg, _ir in spec_meta}
                    ig_by_idx = {idx: ig for idx, _fn, ig, _hv, _deg, _ir in spec_meta}
                    if hv_by_idx:
                        pairs = [(a, b) for a, b in pairs if hv_by_idx.get(a, 0) == 0 or hv_by_idx.get(b, 0) == 0]
                    if opened == 0 and ig_by_idx:
                        pairs = [(a, b) for a, b in pairs if ig_by_idx.get(a, 0) == 1 or ig_by_idx.get(b, 0) == 1]
                    if opened >= 1:
                        tips = [idx for idx, _fn, _ig, hv, deg, _ir in spec_meta if hv == 0 and deg == 1]
                        unres = [idx for idx, _fn, _ig, hv, _deg, _ir in spec_meta if hv == 0]
                        hot = set()
                        if tips:
                            hot.add(max(tips))
                        if unres:
                            hot.add(max(unres))
                        if not hot:
                            hot.add(count - 1)
                        pairs = [(a, b) for a, b in pairs if a in hot or b in hot]
                        pairs.sort(key=lambda ab: (ab[0] + ab[1], ab[1]), reverse=True)
                    for ci_k, cj_k in pairs:
                        p_try_s = proof + [f"t same {ci_k * 256 + cj_k}"]
                        same_res = self._drain_need_same(p_try_s, parse_reply(self.ask(p_try_s)), allow_full=True)
                        if same_res is not None:
                            proof, next_rep = same_res
                            break
                    if next_rep is not None:
                        if opened == 0 and self.spec_max_open < self.spec_budgets[-1]:
                            self.spec_max_open = self.spec_budgets[-1]
                        continue
                collapsed_n = 0
                if opened == 0 and spec_meta:
                    # Deterministically collapse off-goal calls at `opened == 0` with zero branching:
                    # (a) hypothesis calls (`has_val == 0`) whose guard is entailed and body evaluates to a scalar
                    #     (`count` fixed, `held` increases, zero new spec calls);
                    # (b) held non-recursive forwarding wrappers (`has_val == 1, deg == 0, is_rec == 0`,
                    #     e.g. `if mode == 0 then spec.f else spec.g`) when `carry_ks` is empty and opening
                    #     immediately unlocks a `t carry` match for the goal or closes the goal.
                    opened_wraps = set()
                    tried_chain = False
                    for _pass in range(64):
                        near_goal_idxs, scalar_idxs = _spec_open_hints(lines)
                        hyps = [
                            (r[0], False, False, False) for r in sorted(spec_meta, key=lambda r: -r[0])
                            if r[2] == 0 and r[3] == 0 and r[5] == 0
                        ]
                        elem_wraps = [
                            (r[0], True, r[0] in near_goal_idxs, True) for r in sorted(spec_meta, key=lambda r: -r[0])
                            if r[2] == 0 and r[3] == 1 and r[4] == 0
                            and r[1].startswith("__ode2_elem_")
                            and r[0] not in opened_wraps
                        ]
                        near_wraps = [
                            (r[0], True, True, False) for r in sorted(spec_meta, key=lambda r: -r[0])
                            if r[2] == 0 and r[3] == 1 and r[4] == 0 and r[5] == 0
                            and not r[1].startswith("__ode2_elem_")
                            and r[0] in near_goal_idxs and r[0] not in opened_wraps
                        ][:24]
                        goal_elem_fwd = [
                            (r[0], True, False, False) for r in sorted(spec_meta, key=lambda r: -r[0])
                            if r[2] == 1 and r[3] == 0 and r[4] == 0 and r[5] == 0
                            and r[0] not in scalar_idxs and (r[1].startswith("__ode2_elem_") or r[1] in self.promised_elements)
                            and r[0] not in opened_wraps
                        ][:4]
                        fwd_wraps = goal_elem_fwd + [
                            (r[0], True, False, False) for r in sorted(spec_meta, key=lambda r: -r[0])
                            if r[2] == 0 and r[3] == 1 and r[4] == 0 and r[5] == 0
                            and not r[1].startswith("__ode2_elem_")
                            and r[0] not in scalar_idxs and r[0] not in near_goal_idxs and r[0] not in opened_wraps
                        ][:16]
                        # Try this chain once. Repeating it after each scalar hypothesis
                        # probes the same comparisons with a growing arithmetic context.
                        if not tried_chain and not elem_wraps and not rep.carry_ks and any(r[3] and r[4] for r in spec_meta):
                            tip = next((i for i, _, goal, value, deg, rec in spec_meta
                                        if goal and not (value or deg or rec) and i not in scalar_idxs), None)
                            if tip is not None:
                                tried_chain = True
                                hit = self._try_alias_chain(proof, rep, tip)
                                if hit is not None:
                                    if self.finished(hit[1].raw):
                                        return hit[0]
                                    collapsed_n += hit[1].opened - rep.opened
                                    proof, rep = hit
                                    lines, held, count = rep.lines, rep.held, rep.count
                                    spec_meta = rep.spec_meta
                                    break
                        did_one = False
                        for hk, is_wrap, is_near, is_elem in elem_wraps + hyps + near_wraps + fwd_wraps:
                            is_fwd = is_wrap and not is_near and not is_elem
                            p_try = proof + [f"t open {hk}"]
                            nxt = parse_reply(self.ask(p_try))
                            if is_fwd:
                                if nxt.is_shown:
                                    return p_try
                                if nxt.is_need("spec") and nxt.count == count + 1 and nxt.held == held:
                                    opened_wraps.add(hk)
                                    proof = p_try
                                    rep = nxt
                                    lines = rep.lines
                                    count = rep.count
                                    held = rep.held
                                    spec_meta = _parse_spec_meta(lines)
                                    collapsed_n += 1
                                    did_one = True
                                    break
                                continue
                            ok_h = True
                            for _ in range(40):
                                if not nxt.is_need(): break
                                nw = nxt.need_kind
                                if nw == "spec": break
                                if nw == "held" and (is_near or is_elem):
                                    has_m = any(l.startswith("m") for l in nxt.lines)
                                    hks = list(nxt.held_matches) if has_m else list(range(nxt.count))
                                    fm = next(self._iter_held_matches(p_try, hks), None)
                                    if fm is not None:
                                        p_try, nxt = fm
                                        continue
                                    elif nxt.can_hold:
                                        p_try = p_try + ["t hold"]
                                        nxt = parse_reply(self.ask(p_try))
                                        continue
                                    else:
                                        p_try = p_try + ["t open"]
                                        nxt = parse_reply(self.ask(p_try))
                                        continue
                                if nw not in ("below", "entail", "same", "compare"):
                                    ok_h = False; break
                                nf = [parse_row(s, nxt.sparse_rows) for s in nxt.raw_facts]
                                ng = [parse_row(s, nxt.sparse_rows) for s in nxt.raw_goals]
                                if nw in ("entail", "same"):
                                    rp = refutation(nf + [negation(ng[0])], quick=True)
                                    if rp is None: ok_h = False; break
                                    p_try = p_try + proof_text(rp)
                                elif nw == "below":
                                    if refutation(nf + [ng[0]]): p_try = p_try + ["t lt"]
                                    elif refutation(nf + [negation(ng[0])]): p_try = p_try + ["t ge"]
                                    else: ok_h = False; break
                                elif nw == "compare":
                                    if refutation(nf + [negation(ng[0])]) and refutation(nf + [negation(-ng[0])]): p_try = p_try + ["t eq"]
                                    elif refutation(nf + [ng[0]]): p_try = p_try + ["t lt"]
                                    elif refutation(nf + [-ng[0]]): p_try = p_try + ["t gt"]
                                    else: ok_h = False; break
                                nxt = parse_reply(self.ask(p_try))
                            if ok_h and nxt.is_shown:
                                return p_try
                            keep_collapse = (
                                ok_h and nxt.is_need("spec") and (
                                    (is_elem or bool(nxt.carry_ks) or (nxt.count > count and (is_near or nxt.held == held))) if is_wrap
                                    else (nxt.count == count and nxt.held > held)
                                )
                            )
                            if keep_collapse:
                                if is_wrap:
                                    opened_wraps.add(hk)
                                proof = p_try
                                rep = nxt
                                lines = rep.lines
                                count = rep.count
                                held = rep.held
                                spec_meta = _parse_spec_meta(lines)
                                collapsed_n += 1
                                did_one = True
                                break
                        if not did_one:
                            break
                has_y = any(l.startswith("y") for l in lines)
                carry_ks = list(rep.carry_ks) if has_y else list(range(held))
                for k in carry_ks:                             # newest held value first, carried over to the fact asked for
                    if self.hard_refusal or self.furthest_root > start_len: return None
                    trial = proof + [f"t carry {k}"]
                    rep_c = parse_reply(self.ask(trial))
                    if rep_c.is_refused and "at the " not in rep_c.raw:
                        if rep_c.raw.startswith("refused: no such value is held"):
                            break
                        continue
                    done = self._solve_from(trial, rep_c, allow_split=allow_split, split_depth=split_depth, in_spec=True)
                    if done is not None: return done
                    if self.hard_refusal or self.furthest_root > start_len: return None
                self.last, self.last_proof = (before, before_proof) if before else (said, proof)    # (a value that does not carry over is not why no proof is found)
                meta_tail = rep.meta_tail
                opened_now = rep.opened
                if (opened_now - collapsed_n) >= self.spec_max_open or opened_now >= 62 or ((opened_now - collapsed_n) >= 16 and count >= 34):
                    self.spec_fuel_hit = True
                    self.spec_fuel_proof = proof
                    self.last = _spec_limit(opened_now, meta_tail)
                    self.last_proof = proof
                    return None
                if opened >= 1:
                    frontier = _spec_open_order(spec_meta, count, include_interior=False, prefer_chain=True)
                    if not frontier:
                        frontier = _spec_open_order(spec_meta, count, include_interior=True, prefer_chain=True)
                    cap = 3 if opened == 1 else (2 if self.fast_fail else 3)
                    cands = frontier[:cap]
                    any_cands_fuel = False
                    followed = False
                    for k in cands:
                        pending_tries = [(proof + [f"t open {k}"], False)]
                        while pending_tries:
                            p_try, open_first_hold = pending_tries.pop(0)
                            # Step through deterministic inner checks of `openCall` (`below`/`entail`/`same`/`compare`/`held`)
                            # until we either close the `spec` goal, hit the next `need spec`, or fail.
                            # If `t hold` stalls a downstream check (e.g. `if b[0] < 10`), retry once from the
                            # first `t hold` point using `t open`.
                            ok_step, nxt_rep = True, parse_reply(self.ask(p_try))
                            first_hold_prefix = None
                            seen_open_eq = set()
                            for _ in range(24):
                                if not nxt_rep.is_need(): break
                                nw = nxt_rep.need_kind
                                if nw == "spec": break
                                if nw == "held":
                                    has_m = any(l.startswith("m") for l in nxt_rep.lines)
                                    hks = list(nxt_rep.held_matches) if has_m else list(range(nxt_rep.count))
                                    first_match = next(self._iter_held_matches(p_try, hks), None)
                                    if first_match is not None:
                                        p_try, nxt_rep = first_match
                                    elif nxt_rep.held_eqs and any(eq not in seen_open_eq for eq in nxt_rep.held_eqs):
                                        eq_k = next(eq for eq in nxt_rep.held_eqs if eq not in seen_open_eq)
                                        seen_open_eq.add(eq_k)
                                        p_try = p_try + [f"t open_eq {eq_k}"]
                                        nxt_rep = parse_reply(self.ask(p_try))
                                    elif nxt_rep.can_hold and not open_first_hold:
                                        if first_hold_prefix is None:
                                            first_hold_prefix = p_try
                                        p_try = p_try + ["t hold"]
                                        nxt_rep = parse_reply(self.ask(p_try))
                                    else:
                                        open_first_hold = False
                                        p_try = p_try + ["t open"]
                                        nxt_rep = parse_reply(self.ask(p_try))
                                    continue
                                if nw not in ("below", "entail", "same", "compare", "samebyte", "spansplit"):
                                    break
                                nf = [parse_row(s, nxt_rep.sparse_rows) for s in nxt_rep.raw_facts]
                                ng = [parse_row(s, nxt_rep.sparse_rows) for s in nxt_rep.raw_goals]
                                if nw == "samebyte":
                                    p_try = self._samebyte(p_try, nf, ng)
                                    nxt_rep = parse_reply(self.ask(p_try))
                                    continue
                                if nw == "spansplit":
                                    p_try = p_try + _answer_spansplit(nf, ng)
                                    nxt_rep = parse_reply(self.ask(p_try))
                                    continue
                                if nw in ("entail", "same"):
                                    if nw == "entail" and self.wrap_pcs and nxt_rep.at_pc in self.wrap_pcs:
                                        break
                                    rp = refutation(nf + [negation(ng[0])], quick=nw == "same")
                                    if rp is None and nw == "same":
                                        rp = refutation(nf + [negation(ng[0])], quick=False)
                                    if rp is None:
                                        if nw == "entail":
                                            break
                                        ok_step = False; break
                                    p_try = p_try + proof_text(rp)
                                elif nw in ('below', 'compare'):
                                    answer, cuts = _comparison(nw, nf, ng[0])
                                    if not answer:
                                        self._note_inner_arith_fail(nxt_rep, p_try, first_hold_prefix)
                                        # A recursive definition may need a case on a later
                                        # position, just as the first opening can.
                                        done = self._try_return_split(p_try, nxt_rep, cuts, allow_split,
                                                                      split_depth, in_spec=True)
                                        if done is not None: return done
                                        ok_step = False; break
                                    p_try = p_try + [answer]
                                nxt_rep = parse_reply(self.ask(p_try))
                            if not ok_step:
                                if first_hold_prefix is not None:
                                    pending_tries.append((first_hold_prefix, True))
                                continue
                            extends = nxt_rep.is_need('spec') and nxt_rep.opened > 0
                            if extends:
                                # Follow a new tip before going back to older equations.
                                # Keep the verifier's reply with its prefix. As before,
                                # from the third opening on follow only one extension.
                                if nxt_rep.count <= count and nxt_rep.held <= held and not nxt_rep.carry_ks:
                                    continue
                                if followed and opened >= 3:
                                    continue
                                followed = True
                            if nxt_rep.is_refused and nxt_rep.raw.startswith("refused: definitions opened one inside another, too many deep"):
                                if self.depth_hit is None:
                                    self.depth_hit = (p_try, nxt_rep.raw)
                                continue
                            self.spec_fuel_hit = False
                            closed_spec = not (nxt_rep.is_need("spec") or nxt_rep.is_need("held") or nxt_rep.is_need("samebyte") or nxt_rep.is_need("spansplit"))
                            done = self._solve_from(p_try, nxt_rep, allow_split=allow_split,
                                                    split_depth=split_depth, in_spec=not closed_spec)
                            if done is not None: return done
                            if self.spec_fuel_hit:
                                any_cands_fuel = True
                                if extends and self.spec_max_open < self.spec_budgets[-1]:
                                    return None
                            if self.hard_refusal or self.furthest_root > start_len:
                                if any_cands_fuel: self.spec_fuel_hit = True
                                return None
                            if not extends and first_hold_prefix is not None and not self.spec_fuel_hit:
                                pending_tries.append((first_hold_prefix, True))
                    if any_cands_fuel:
                        self.spec_fuel_hit = True
                    if opened >= 1:
                        return None
                any_fuel_hit = False
                prev_max = self.spec_max_open
                # In fast-fail mode, still try at most 2 goal-component interior calls at the top
                # of a fresh `need spec` (`opened == 0`, after frontier calls fail) so a `while` + `join`
                # loop whose shared invariant call has `deg == 2` closes in 1 open instead of stalling.
                inc_int = (not self.fast_fail) or (
                    opened == 0 and sum(1 for r in spec_meta if r[3] == 0 and r[2] == 1 and r[4] >= 2) <= 2
                )
                open_order = _spec_open_order(spec_meta, count, include_interior=inc_int, prefer_chain=(opened >= 1))
                if not inc_int and spec_meta and any(
                    r[3] == 0 and r[4] >= 2 for r in spec_meta
                ):
                    self.fast_limit_reasons.add("shallow spec frontier (interior defs skipped)")
                if not open_order:
                    open_order = list(reversed(range(count)))
                budgets = tuple(b + collapsed_n for b in self.spec_budgets) if opened == 0 else (prev_max,)
                recursive = {row[0] for row in spec_meta if row[5]}
                tried_each_here = False
                for bud_i, bud in enumerate(budgets):
                    self.spec_max_open = bud
                    any_fuel_hit = False
                    for k in open_order:
                        if self.hard_refusal:
                            self.spec_max_open = prev_max
                            return None
                        self.spec_fuel_hit = False
                        done = self.solve(proof + [f"t open {k}"], allow_split=allow_split, split_depth=split_depth, in_spec=True)
                        if done is not None:
                            self.spec_max_open = prev_max
                            return done
                        if self.hard_refusal or self.furthest_root > start_len:
                            self.spec_max_open = prev_max
                            return None
                        if self.spec_fuel_hit:
                            any_fuel_hit = True
                            # Deepen the recursive chain first. Opening a wrapper
                            # alone is not progress down that chain.
                            if k in recursive and bud_i + 1 < len(budgets):
                                break
                    if opened == 0 and not tried_each_here and (not any_fuel_hit or bud_i == 1):
                        tried_each_here = True
                        self.spec_max_open = prev_max
                        done_each = self._try_range_each(proof[:start_len], said, allow_split, split_depth)
                        if done_each is not None:
                            return done_each
                    if not any_fuel_hit:
                        break
                self.spec_max_open = prev_max
                if self.depth_hit is not None and not self.hard_refusal and opened == 0:
                    dh_proof, dh_said = self.depth_hit
                    self.last = dh_said
                    self.last_proof = dh_proof
                    self.note(dh_proof, dh_said)
                if any_fuel_hit:
                    self.spec_fuel_hit = True
                    if self.fast_fail:
                        self.fast_limit_reasons.add(f"spec unfolding limit ({budgets[-1]})")
                    if opened == 0:
                        top_b = budgets[-1]
                        self.last = _spec_limit(top_b, meta_tail)
                        self.last_proof = self.spec_fuel_proof
                if opened == 0 and not self.hard_refusal:
                    done_c = self._try_choices(proof[:start_len], rep, None, allow_split, split_depth, False)
                    if done_c is not None:
                        return done_c
                if (
                    opened == 0
                    and self.first_inner_arith_fail is not None
                    and self.first_inner_arith_fail[0] == start_len
                    and not self.hard_refusal
                    and (self.best_last is None or self.best_last_in_spec)
                ):
                    self.fail(self.first_inner_arith_fail[2], self.first_inner_arith_fail[1], force=True, in_spec=True)
                return None
            elif what == "held" and rep.fresh:                 # a value becomes held here: held; in the search that opens such values, opened
                self.saw_fresh = True
                if self.open_new:
                    with self.speculative(restore_diag=True) as ok_o:
                        done = self.solve(proof + ["t open"], allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                        if done is not None:
                            ok_o[0] = True
                            return done
                    if self.hard_refusal or self.hold_fallback_left <= 0:
                        return None
                    self.hold_fallback_left -= 1               # the search after `t open` found no proof: it is held
                return self.solve(proof + ["t hold"], allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
            elif what == "held":                               # which value held is of a use with the same things
                has_m = any(l.startswith("m") for l in lines)
                held_ks = list(rep.held_matches) if has_m else list(range(rep.count))
                start_len = len(proof)
                before, before_proof = self.last, self.last_proof
                # Collect any not-yet-opened non-recursive wrapper calls (such as `out Struct` field
                # projections, before or after canonicalization) in `s.spec` whose definition body
                # directly mentions the wanted function.
                wanted_call = None
                wanted_fn = None
                held_calls = []
                call_counts = {}
                opened_eq_calls = set()
                for hl in lines:
                    if hl.startswith("wanted "):
                        wanted_call = hl[7:]
                        wanted_fn = wanted_call.split("(", 1)[0]
                    elif hl.startswith("held ") or hl.startswith("held_eq "):
                        parts = hl.split(" ", 2)
                        if len(parts) == 3 and " = " in parts[2]:
                            h_idx = int(parts[1])
                            h_call = parts[2].split(" = ", 1)[0]
                            if hl.startswith("held_eq "):
                                opened_eq_calls.add(h_call)
                            else:
                                held_calls.append((h_idx, h_call))
                            call_counts[h_call] = call_counts.get(h_call, 0) + 1
                open_hist = getattr(self, "_open_held_hist", ())
                opened_hcs = {hc for hc, _, _ in open_hist}
                inside_opening = any(
                    call_counts.get(hc, 0) == 1 and hc not in opened_eq_calls
                    for hc, _, _ in open_hist
                )
                draining_row = any(
                    call_counts.get(hc, 0) >= 2 and wc == wanted_call
                    for hc, wc, _ in open_hist
                )
                elem_ks = []
                if wanted_fn is not None:
                    for i, hc in held_calls:
                        h_fn = hc.split("(", 1)[0]
                        callees = self.def_calls.get(h_fn, ())
                        if (
                            call_counts[hc] == 1
                            and hc not in opened_hcs
                            and h_fn != wanted_fn
                            and h_fn not in callees
                            and wanted_fn in callees
                        ):
                            elem_ks.append((i, hc))
                if elem_ks and not inside_opening and (draining_row or not held_ks):
                    prev_hist = open_hist
                    saved_fuel_hit = self.spec_fuel_hit
                    self._open_held_hist = open_hist + ((elem_ks[0][1], wanted_call, len(held_calls)),)
                    try:
                        with self.speculative(restore_diag=True, fallback_last=before, fallback_proof=before_proof) as ok_oh:
                            done = self.solve(proof + [f"t open_held {elem_ks[0][0]}"], allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                            if done is not None:
                                ok_oh[0] = True
                                return done
                    finally:
                        self._open_held_hist = prev_hist
                    self.spec_fuel_hit = saved_fuel_hit
                prev_outer_hist = open_hist
                if not inside_opening:
                    self._open_held_hist = ()
                try:
                    matched_any = False
                    for trial, trial_rep in self._iter_held_matches(proof, held_ks):
                        if self.hard_refusal or self.furthest_root > start_len:
                            return None
                        matched_any = True
                        done = self._solve_from(trial, trial_rep, allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                        if done is not None: return done
                        break                                      # commit to proven `t held k` match (avoids 2^K backtracking into `t open`)
                    if matched_any:
                        if self.spec_fuel_hit or in_spec or self.hard_refusal or self.furthest_root > start_len or self.held_fallback_left <= 0:
                            return None
                        self.held_fallback_left -= 1               # bounded non-fuel fallback when an outer held value needs unfolding
                    else:
                        self.last, self.last_proof = before, before_proof
                    if self.hard_refusal: return None
                    if rep.can_hold:
                        with self.speculative(restore_diag=True) as ok_h:
                            done = self.solve(proof + ["t hold"], allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                            if done is not None:
                                ok_h[0] = True
                                return done
                        if self.spec_fuel_hit or self.hold_fallback_left <= 0:
                            return None
                        self.hold_fallback_left -= 1               # bounded fallback to `t open` when a held symbol needs unfolding
                    if in_spec:
                        # Bound nested `t open` inside `need held` against the active iterative-deepening
                        # `spec_max_open` budget so opening a wrapper `def` (e.g. `cc_block_w` -> `cc_state8`)
                        # cannot unroll a recursive spec `def` for 20+ rounds before backtracking to open the
                        # loop-exit invariant call first.
                        tail_opens = 0
                        tail_branches = 0
                        for tok in reversed(proof):
                            if tok == "t open" or tok.startswith("t open_eq "):
                                tail_opens += 1
                            elif tok.startswith("t open "):
                                tail_opens += 1
                                break
                            elif tok in ("t lt", "t ge"):
                                tail_branches += 1
                            elif tok.startswith(("t eq", "t gt", "Q ", "q ")):
                                continue
                            else:
                                break
                        if tail_branches >= max(4, 2 * self.spec_max_open) or tail_opens >= max(12, 8 * self.spec_max_open):
                            self.spec_fuel_hit = True
                            if len(proof) >= len(self.spec_fuel_proof):
                                self.spec_fuel_proof = list(proof)
                            return None
                    for eq_k in rep.held_eqs:
                        saved_fuel_hit = self.spec_fuel_hit
                        with self.speculative(restore_diag=True, fallback_last=before, fallback_proof=before_proof) as ok_e:
                            done = self.solve(proof + [f"t open_eq {eq_k}"], allow_split=allow_split, split_depth=split_depth, in_spec=in_spec)
                            if done is not None:
                                ok_e[0] = True
                                return done
                        self.spec_fuel_hit = saved_fuel_hit
                    done = self.solve(proof + ["t open"], allow_split=allow_split, split_depth=split_depth, in_spec=in_spec) # no value held fits: the use is opened where it is met
                    if done is not None: return done
                    if self.hard_refusal: return None
                    if not self.last or (self.last.startswith("refused:") and parse_reply(self.last).is_held_mismatch):
                        self.last = said; self.last_proof = proof
                    self.note(proof, said + ' (no value held fits, and opening the use does not do)')
                    return None
                finally:
                    self._open_held_hist = prev_outer_hist
            else: raise SystemExit(f"prove: the verifier needs what this prover does not know: {said}")


_ORIG_PROVER = Prover
_ORIG_PROVER_INIT = Prover.__init__
_ORIG_PROVER_ASK = Prover.ask
_ORIG_REFUTATION = refutation
_ORIG_SESSION_EXE = session.EXE


# What the last message says where the quick search stopped early and the long search, made after it, found no
# proof either and ended at a question of the verifier: the coder is then told how such a question is
# answered (`ode_audit._raise_pack_proof_error`).
BOTH_SEARCHES = "the quick search stopped early, and the long search found no proof either"


def goes_on(stopped):
    """After the quick search stopped saying `stopped`: may the long search find a proof? It may where the
    verifier's last word is a `need` (a question a longer search may answer) or a refusal that only says a
    guess of the prover was wrong. A refusal of the function itself is the same at any effort."""
    marker = "The verifier's last word:\n"
    if marker not in stopped: return False             # (not the end of a search)
    tail = stopped.split(marker, 1)[1]
    try:
        rep = parse_reply(tail)
    except SystemExit:
        return "fast-fail:" in stopped
    return rep.kind == "need" or (rep.is_refused and rep.is_spec_local)


def after_both(stopped):
    """The long search's last message `stopped`, saying that the quick search had stopped early before it.
    As it is where the long search ended at a refusal of the function itself (no question is left to answer),
    or says something of its own after `found` (the budget it went over)."""
    if not goes_on(stopped): return stopped
    return stopped.replace(" found. The verifier's last word:\n", f" found ({BOTH_SEARCHES}). The verifier's last word:\n")


def _minimize_proof(p, proof):
    """Trim redundant `t open` / `t next` steps without ever discarding an already-found proof."""
    # `t nosplit 0` answers the question; the verifier needs it only before a split that is for a later read. (Without the last one it is asked again.)
    short = [x for x, after in zip(proof, [*proof[1:], "t split"]) if x != "t nosplit 0" or after.startswith("t split")]
    proof = short if len(short) < len(proof) and p.finished(p.ask(short)) else list(proof)
    if len(proof) >= 200:
        return proof
    k = len(proof) - 1
    while k >= 0:
        if proof[k].startswith("t open") or proof[k] == "t next":
            try:
                if p.finished(p.ask(proof[:k] + proof[k + 1:])):
                    del proof[k]
                else:
                    # Removing any line in this run gives the same failed proof.
                    while k and proof[k - 1] == proof[k]:
                        k -= 1
            except GaveUp:
                break
        k -= 1
    return proof


class ProofFailure(SystemExit):
    """`SystemExit` carrying modular proof failures of remaining functions in the same file (`also`)."""
    def __init__(self, msg, also=()):
        super().__init__(msg)
        self.also = list(also)


# The searches made of a function, in this order, each `(quick, opens)`: a quick one, then a long one; then, where neither found a proof
# and a value became held in it, one that opens the definitions of such values.
EFFORTS = ((True, False), (False, False), (False, True))


def _prove_one_function(symbol, places_text, statement_out, out, done_prefix, later, efforts, spec, reg_list, *,
                        max_asks_cap=None, max_work_cap=None, max_solver_cap=None, history=None):
    """Find the proof of one function `symbol`; return `(done_lines, queries, n_lines)` or raise `SystemExit`."""
    p, early = None, False
    previous_queries = 0
    saw_fresh, before_open = False, None
    def opens_next(nth):
        """Whether a search comes after search `nth`: the one that opens what becomes held only where a search before met such a value."""
        return nth + 1 < len(efforts) and (not efforts[nth + 1][1] or saw_fresh)
    for nth, (fast_fail, open_new) in enumerate(efforts):
        try:
            keep, marked, marked_result, marked_frame, marked_frame_result, drop_frame, loose_frame, drop_vec, drop_arrays, drop_quiet, runs = {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, 0
            trace_exprs, instrs, raw_ins, has_range_ensures = fn_statement_info(statement_out, symbol, reg_list)
            # The decoder, rather than the producer's label map, says where
            # the instructions begin. Check supplied annotations here too.
            starts = {pc for pc, *_ in raw_ins}
            preseeded = False
            wrap_pcs, join_slots = set(), {}
            for kind, pc, body in _sites(places_text):
                if pc not in starts:
                    raise SystemExit(f"prove: {symbol} has no instruction at {pc} for the {kind}")
                if kind == "wrap":
                    wrap_pcs.add(pc)
                elif kind == "loop":
                    keep[pc] = loop_written_regs(raw_ins, pc, reg_list)
                    preseeded = True
                elif kind == "join":
                    join_slots[pc] = [int(m[1]) for line in body if (m := re.fullmatch(r"slot \w+ = (-?\d+)", line))]
            max_asks = int(os.environ.get("ODE_PROVE_MAX_ASKS", "4000" if fast_fail else "6000"))
            max_lives = int(os.environ.get("ODE_PROVE_MAX_LIVES", "320" if fast_fail else "500"))
            max_churn = int(os.environ.get("ODE_PROVE_MAX_CHURN", "120" if fast_fail else "2500"))
            max_fact_work = int(os.environ.get("ODE_PROVE_MAX_WORK", "1200000" if fast_fail else "2000000"))
            max_solver_work = int(os.environ.get("ODE_PROVE_MAX_SOLVER_WORK", "20000000" if fast_fail else "40000000"))
            if max_asks_cap is not None:
                max_asks = min(max_asks, max_asks_cap) if max_asks > 0 else max_asks_cap
            if max_work_cap is not None:
                max_fact_work = min(max_fact_work, max_work_cap) if max_fact_work > 0 else max_work_cap
            if max_solver_cap is not None:
                max_solver_work = min(max_solver_work, max_solver_cap) if max_solver_work > 0 else max_solver_cap
            timeout_s = float(os.environ.get("ODE_PROVE_TIMEOUT", "0"))
            fn_deadline = time.time() + timeout_s if timeout_s > 0 else None
            prev_place_lines = None
            prev_fail = None
            def _dedup_regs(arg):
                idxs = arg if isinstance(arg, (list, tuple)) else [arg]
                return list(dict.fromkeys(reg_list[i] for i in idxs if 0 <= i < len(reg_list)))
            def _dedup_slots(arg):
                return list(dict.fromkeys(arg if isinstance(arg, (list, tuple)) else [arg]))
            def _emit_fail(fin_last_v, fin_proof_v, lines_v, tot_runs_v, is_fast, is_hard, limit_reasons):
                write_records(out, encode_proof_lines(lines_v + fin_proof_v))
                if is_fast and not is_hard and limit_reasons:
                    why_s = ", ".join(sorted(limit_reasons))
                    raise SystemExit(
                        f"prove: no proof of {symbol} found (quick search stopped early at {why_s} after "
                        f"{tot_runs_v} verifier queries). "
                        f"The verifier's last word:\n{fin_last_v}"
                    )
                raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{fin_last_v}")
            tot_fact_work = 0
            tot_solver_work = 0
            seed_proof = []
            while True:
                cur_place_lines = places(places_text, keep, marked, regs=reg_list, marked_result=marked_result, marked_frame=marked_frame, marked_frame_result=marked_frame_result, drop_frame=drop_frame, loose_frame=loose_frame, drop_vec=drop_vec, drop_arrays=drop_arrays, drop_quiet=drop_quiet)
                head = list(done_prefix) + [f"for {symbol}"] + cur_place_lines
                # Revising a loop or join does not buy one more query. Keep
                # the proposed places for diagnostic replay, not the refusal
                # of the previous places, which the prover just corrected.
                if max_asks > 0 and runs >= max_asks:
                    if history:
                        history[-1]['limit'] = 'query budget'
                    saw_fresh = saw_fresh or (p is not None and p.saw_fresh)
                    if opens_next(nth):
                        early = True
                        break
                    write_records(out, encode_proof_lines(head + seed_proof))
                    raise SystemExit(f'prove: no proof of {symbol} found (search budget exceeded after '
                                     f'{runs} verifier queries; no query left for a retry).')
                rem_fact_work = max_fact_work - tot_fact_work if max_fact_work > 0 else None
                rem_solver_work = max_solver_work - tot_solver_work if max_solver_work > 0 else None
                # Budget counters restart for the full pass; the count we
                # report must still include the quick pass and every retry.
                if p is not None:
                    previous_queries += p.runs
                    saw_fresh = saw_fresh or p.saw_fresh
                p = Prover(statement_out, head, out, later, history=history, has_range_ensures=has_range_ensures,
                           budget=max_asks - runs if max_asks > 0 else None, until=fn_deadline,
                           trace_exprs=trace_exprs, instrs=instrs, reg_list=reg_list, wrap_pcs=wrap_pcs,
                           max_lives=max_lives if max_lives > 0 else None,
                           fast_fail=fast_fail, open_new=open_new,
                           max_churn=max_churn if max_churn > 0 else None,
                           max_fact_work=rem_fact_work,
                           max_solver_work=rem_solver_work)
                p.last = ""
                p.last_proof = []
                try:
                    used_seed = False
                    if seed_proof:
                        rep0 = parse_reply(p.ask(seed_proof))
                        if rep0.is_shown or p.finished(rep0.raw) or rep0.is_need() or "at the " in rep0.raw:
                            used_seed = True
                            proof = p._solve_from(list(seed_proof), rep0, allow_split=False)
                        else:
                            seed_proof = []
                            proof = p.solve([], allow_split=False)
                    else:
                        proof = p.solve([], allow_split=False)
                    if proof is None and used_seed:
                        seed_proof = []
                        p.furthest_root = 0
                        p.hard_refusal = False
                        p.first_inner_arith_fail = None
                        p.spec_fuel_hit = False
                        proof = p.solve([], allow_split=False)
                    if proof is None and p.saw_undecided_split and not p.hard_refusal:
                        p.furthest_root = 0
                        p.first_inner_arith_fail = None
                        p.spec_fuel_hit = False
                        proof = p.solve([], allow_split=True)
                except GaveUp as ge:
                    if (
                        p.first_inner_arith_fail is not None
                        and p.first_inner_arith_fail[0] == p.furthest_root
                        and p.best_last_in_spec
                        and not p.hard_refusal
                    ):
                        fin_last = p.first_inner_arith_fail[1]
                        fin_proof = p.first_inner_arith_fail[2]
                    else:
                        fin_last = p.best_last or p.last or "prover search budget exceeded"
                        fin_proof = p.best_last_proof if p.best_last is not None else p.last_proof
                        if (
                            p.deepest_said is not None
                            and not p.hard_refusal
                            and (p.best_last is None or (p.best_last_in_spec and len(p.deepest_proof) > len(fin_proof)))
                        ):
                            fin_last = p.deepest_said
                            fin_proof = p.deepest_proof
                    tot_runs = runs + p.runs
                    p.close()
                    write_records(out, encode_proof_lines(p.lines + fin_proof))
                    why = f", {ge.args[0]}" if ge.args and isinstance(ge.args[0], str) else ""
                    raise SystemExit(stopped_text(symbol, fin_last, tot_runs, why))
                except Unkept as e:
                    drop_rs = set(_dedup_regs(e.args[1]))
                    old_keep = keep.get(e.args[0], reg_list)
                    new_keep = [r for r in old_keep if r not in drop_rs]
                    if len(new_keep) == len(old_keep):
                        p.close()
                        raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                    keep[e.args[0]] = new_keep
                    seed_proof = list(p.last_proof)
                    runs += p.runs
                    tot_fact_work += p.fact_work
                    tot_solver_work += p.solver_work
                    p.close()
                    if prev_place_lines is not None:
                        next_place_lines = places(places_text, keep, marked, regs=reg_list, marked_result=marked_result, marked_frame=marked_frame, marked_frame_result=marked_frame_result, drop_frame=drop_frame, loose_frame=loose_frame, drop_vec=drop_vec, drop_arrays=drop_arrays, drop_quiet=drop_quiet)
                        if next_place_lines == prev_place_lines:
                            # Fallback converged back to the exact preseeded places: no register was
                            # saved and restored across the loop, so re-running cannot change the result.
                            fl, fp, pl, ff, hr, lr = prev_fail
                            _emit_fail(fl, fp, pl, runs, ff, hr, lr)
                    continue
                except UnkeptFrame as e:
                    # A slot the join names and keeps: let it take a fresh value there. Any other: drop it.
                    bad_slots = _dedup_slots(e.args[1])
                    progressed = False
                    for slot in bad_slots:
                        if slot in join_slots.get(e.args[0], []) and slot not in loose_frame.get(e.args[0], []):
                            loose_frame[e.args[0]] = loose_frame.get(e.args[0], []) + [slot]
                            progressed = True
                        elif slot not in drop_frame.get(e.args[0], []):
                            drop_frame[e.args[0]] = drop_frame.get(e.args[0], []) + [slot]
                            progressed = True
                    if not progressed: raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                    seed_proof = list(p.last_proof)
                    runs += p.runs
                    tot_fact_work += p.fact_work
                    tot_solver_work += p.solver_work
                    p.close()
                    continue
                except UnkeptVec as e:
                    bad_vregs = [v for v in dict.fromkeys(e.args[1]) if v >= 0]
                    cur_dv = drop_vec.get(e.args[0], [])
                    added = [v for v in bad_vregs if v not in cur_dv]
                    if not added:
                        p.close()
                        raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                    drop_vec[e.args[0]] = cur_dv + added
                    seed_proof = list(p.last_proof)
                    runs += p.runs
                    tot_fact_work += p.fact_work
                    tot_solver_work += p.solver_work
                    p.close()
                    continue
                except DropArray as e:
                    pc, cur = e.args[0], drop_arrays.get(e.args[0], [])
                    added = [run for run in e.args[1] if run not in cur]
                    if not added:
                        p.close()
                        raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                    drop_arrays[pc] = cur + added
                    seed_proof = list(p.last_proof)
                    runs += p.runs
                    tot_fact_work += p.fact_work
                    tot_solver_work += p.solver_work
                    p.close()
                    continue
                except Marked as e:
                    cur = marked.get(e.args[0], [])
                    new_rs = [r for r in _dedup_regs(e.args[1]) if r not in cur]
                    if not new_rs: raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                    marked[e.args[0]] = cur + new_rs
                    seed_proof = []
                    runs += p.runs
                    tot_fact_work += p.fact_work
                    tot_solver_work += p.solver_work
                    p.close()
                    continue
                except MarkedResult as e:
                    cur = marked_result.get(e.args[0], [])
                    new_rs = [r for r in _dedup_regs(e.args[1]) if r not in cur]
                    if not new_rs: raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                    marked_result[e.args[0]] = cur + new_rs
                    seed_proof = []
                    runs += p.runs
                    tot_fact_work += p.fact_work
                    tot_solver_work += p.solver_work
                    p.close()
                    continue
                except MarkedFrame as e:
                    cur = marked_frame.get(e.args[0], [])
                    new_ss = [s for s in _dedup_slots(e.args[1]) if s not in cur]
                    if not new_ss: raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                    marked_frame[e.args[0]] = cur + new_ss
                    seed_proof = []
                    runs += p.runs
                    tot_fact_work += p.fact_work
                    tot_solver_work += p.solver_work
                    p.close()
                    continue
                except MarkedFrameResult as e:
                    cur = marked_frame_result.get(e.args[0], [])
                    new_ss = [s for s in _dedup_slots(e.args[1]) if s not in cur]
                    if not new_ss: raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                    marked_frame_result[e.args[0]] = cur + new_ss
                    seed_proof = []
                    runs += p.runs
                    tot_fact_work += p.fact_work
                    tot_solver_work += p.solver_work
                    p.close()
                    continue
                except DropQuiet as e:
                    cur = drop_quiet.setdefault(e.args[0], [])
                    if e.args[1] in cur:
                        p.close()
                        raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                    cur.append(e.args[1])
                    seed_proof = []
                    runs += p.runs
                    tot_fact_work += p.fact_work
                    tot_solver_work += p.solver_work
                    p.close()
                    continue
                except NoPlace:
                    p.close()
                    write_records(out, encode_proof_lines(p.lines + p.last_proof))
                    raise SystemExit(f"prove: no proof of {symbol} found. The verifier's last word:\n{p.last}")
                if proof is None:
                    fin_last = p.best_last or p.last
                    fin_proof = p.best_last_proof if p.best_last is not None else p.last_proof
                    if preseeded and not (p.hard_refusal and "path returned to" in (fin_last or "")):
                        # Fallback in case a loop saved and restored a register across the loop body.
                        # If clearing `keep` already renders the exact same places (all excluded regs
                        # were already named in `place`), skip launching a duplicate Prover session.
                        fallback_place_lines = places(places_text, {}, marked, regs=reg_list, marked_result=marked_result, marked_frame=marked_frame, marked_frame_result=marked_frame_result, drop_frame=drop_frame, loose_frame=loose_frame, drop_vec=drop_vec, drop_arrays=drop_arrays, drop_quiet=drop_quiet)
                        if fallback_place_lines != cur_place_lines:
                            prev_place_lines = cur_place_lines
                            prev_fail = (fin_last, fin_proof, list(p.lines), p.fast_fail, p.hard_refusal, set(p.fast_limit_reasons))
                            keep, preseeded = {}, False
                            seed_proof = []
                            runs += p.runs
                            tot_fact_work += p.fact_work
                            tot_solver_work += p.solver_work
                            p.close()
                            continue
                    # Preserve partial proof at the deepest failure so callers can run `locate()` on the exact point.
                    tot_runs = runs + p.runs
                    _emit_fail(fin_last, fin_proof, p.lines, tot_runs, p.fast_fail, p.hard_refusal, p.fast_limit_reasons)
                if p.observer is not None:
                    p.observer.trim_from = p.runs
                proof = _minimize_proof(p, proof)
                wire_proof = encode_proof_lines(p.lines + proof)
                res_done = wire_proof
                res_runs = previous_queries + p.runs
                res_len = len(wire_proof) - len(p.lines)
                p.close()
                return res_done, res_runs, res_len
        except SystemExit as stop:
            if p is not None:
                saw_fresh = saw_fresh or p.saw_fresh
                p.close()
            # the quick search found no proof: the long one is made where it may find one
            if goes_on(str(stop)) and opens_next(nth):
                if efforts[nth + 1][1]:
                    before_open = stop                         # told if the search that opens finds none either
                else:
                    s_msg = str(stop)
                    early = ("stopped early" in s_msg or "fast-fail:" in s_msg)
                continue
            stop = before_open or stop
            if early: raise SystemExit(after_both(str(stop))) from stop
            raise stop


def _prove_jobs():
    raw = os.environ.get("ODE_PROVE_JOBS", "").strip()
    if raw:
        try:
            return max(1, int(raw))
        except ValueError:
            return 1
    return max(1, min(os.cpu_count() or 1, 16))


_FORK_CTX = None


def _fork_prove_worker(item):
    """Top-level worker for forked child processes in `discover()`.
    Inherits read-only `statement_out`, `efforts`, `spec`, `reg_list` copy-on-write."""
    symbol, places_text, tmp_out, history_mode = item
    statement_out, efforts, spec, reg_list = _FORK_CTX
    if history_mode == "counts":
        hist = SearchCounts.Attempts()
    elif history_mode == "events":
        hist = []
    else:
        hist = None
    try:
        sec, fn_runs, fn_len = _prove_one_function(
            symbol, places_text, statement_out, tmp_out, [], (), efforts,
            spec, reg_list, history=hist,
        )
        return ("ok", sec, fn_runs, fn_len, list(hist) if hist is not None else None)
    except SystemExit as stop:
        return ("err", str(stop), list(hist) if hist is not None else None)


_ORIG_PROVE_ONE_FUNCTION = _prove_one_function


def prove(spec_text, targets, statement_out, out, *, collect_all=False, stmt_lines=None, search=None, assumed={}):
    """targets: [(object, symbol, the text of its places)]. Writes the statement and the proof; gives
    {symbol: (search queries, lines found)}. When `collect_all=True` and an earlier helper fails,
    also checks remaining functions modularly against callees' contracts and attaches their refusals.
    ASSUMED: the functions that are called and are not there, as for `statement`."""
    numbers = discover(spec_text, targets, statement_out, out, collect_all=collect_all,
                       stmt_lines=stmt_lines, search=search, assumed=assumed)
    with open(statement_out, "rb") as f: lines = records(f.read())
    with tempfile.TemporaryDirectory(prefix="ode_prove_") as tmp:
        said = subprocess.run([EXE, *question(tmp, lines, out, assumed=assumed)], capture_output=True, text=True).stdout
    if not accepted(said, assumed):
        raise SystemExit(f'prove: the verifier does not take the proof that was found:\n{said[:400]}')
    return numbers


def discover(spec_text, targets, statement_out, out, *, collect_all=False, stmt_lines=None,
             search=None, assumed={}):
    """Find candidate records, not a verdict. The caller must verify them."""
    functions = ordered([(obj, symbol) for obj, symbol, _ in targets], assumed=assumed)
    places_of = {symbol: text for _, symbol, text in targets}
    efforts = EFFORTS
    spec = ode.Spec(spec_text)
    if stmt_lines is None:
        stmt_lines = statement(spec_text, functions, assumed=assumed)
    write_records(statement_out, stmt_lines)
    table_path = table_for(statement_out)
    reg_list = REGISTERS_ARM if table_path.endswith("arm64.tab") else REGISTERS
    cdir = (
        proof_cache.cache_dir()
        if (Prover.__init__ is _ORIG_PROVER_INIT and Prover.ask is _ORIG_PROVER_ASK)
        else None
    )
    cache_inputs = proof_cache.key_inputs(stmt_lines) if cdir else None
    # Allocate in program order. Secondary diagnostics run concurrently,
    # each writing to its own function's record.
    if search is not None:
        search.clear()
        attempts = SearchCounts.Attempts if isinstance(search, SearchCounts) else list
        for _, symbol in functions:
            search[symbol] = dict(role='primary', source='not started', attempts=attempts())

    def record(symbol, source):
        if search is not None:
            search[symbol]['source'] = source
            return search[symbol]['attempts']

    def observe(symbol, lines):
        # The key describes the question. This digest describes the exact
        # answer used this time, excluding the section's own `for` line.
        if isinstance(search, SearchCounts):
            raw = record_text(lines).encode('utf-8')
            search[symbol].update(records_sha256=hashlib.sha256(raw).hexdigest(), record_count=len(lines))

    def cached(symbol, key, mapping):
        lines = proof_cache.lookup_verified(cdir, key, mapping, session.EXE, table_path, statement_out, symbol)
        if lines is None:
            return None
        # A proof of the contract can omit a fact the author asked to show.
        # Compare the declarations as well as verifying the derivation.
        required = places(places_of[symbol], regs=reg_list)
        if proof_cache.annotations(lines) != proof_cache.annotations(required):
            return None
        return lines

    def _secondary_from_err(sym_k, ex_msg, pf_path):
        if ("search budget exceeded" in ex_msg or "fast-fail:" in ex_msg or
                "stopped early" in ex_msg) and not re.search(r"(?m)^refused:", ex_msg):
            return None
        ex_pc, _ex_fn, ex_reason = locate_failure(statement_out, pf_path, ex_msg, sym_k)
        return {"can_sym": sym_k, "pc": ex_pc, "reason": ex_reason, "msg": ex_msg}

    def _run_extra_probes(later_syms, pre_outcomes=None):
        from concurrent.futures import ThreadPoolExecutor
        extra_asks = int(os.environ.get("ODE_PROVE_EXTRA_MAX_ASKS", "64"))
        extra_work = int(os.environ.get("ODE_PROVE_EXTRA_MAX_WORK", "40000"))
        extra_solver = int(os.environ.get("ODE_PROVE_EXTRA_MAX_SOLVER_WORK", "2000000"))
        pre_outcomes = pre_outcomes or {}

        def _check_extra(item):
            idx_k, sym_k = item
            if search is not None:
                search[sym_k]['role'] = 'diagnostic'
            if sym_k in pre_outcomes:
                outcome, tmp_pf_k = pre_outcomes[sym_k]
                try:
                    if outcome[0] == "ok":
                        record(sym_k, 'search')
                        return None
                    record(sym_k, 'search')
                    return _secondary_from_err(sym_k, outcome[1], tmp_pf_k)
                finally:
                    try:
                        if tmp_pf_k and os.path.exists(tmp_pf_k): os.unlink(tmp_pf_k)
                    except OSError:
                        pass
            tmp_pf = f"{out}.extra.{idx_k}"
            try:
                if cdir:
                    ck_k, _, n2c_k = proof_cache.build_fn_key(cache_inputs, sym_k, places_of[sym_k], table_path)
                    if ck_k and cached(sym_k, ck_k, n2c_k) is not None:
                        record(sym_k, 'cache')
                        return None
                _prove_one_function(
                    sym_k, places_of[sym_k], statement_out, tmp_pf, [], (), EFFORTS[:1], spec, reg_list,
                    max_asks_cap=extra_asks,
                    max_work_cap=extra_work,
                    max_solver_cap=extra_solver,
                    history=record(sym_k, 'search'),
                )
                return None
            except SystemExit as ex_stop:
                return _secondary_from_err(sym_k, str(ex_stop), tmp_pf)
            finally:
                try:
                    if os.path.exists(tmp_pf): os.unlink(tmp_pf)
                except OSError:
                    pass

        with ThreadPoolExecutor(max_workers=min(8, len(later_syms))) as ex_pool:
            return [r for r in ex_pool.map(_check_extra, enumerate(later_syms)) if r is not None]

    # Modular `--only` discovery: every function is proved independently against callees' contracts
    # with an O(1) per-function head (`done_prefix=[]`, `later=()`) and assembled in topological order.
    pre_resolved = {}
    cache_keys = {}
    pending = []
    for at, (_obj, symbol) in enumerate(functions):
        ckey, cur_to_norm, norm_to_cur = (
            proof_cache.build_fn_key(cache_inputs, symbol, places_of[symbol], table_path)
            if cdir else (None, {}, {})
        )
        cache_keys[at] = (ckey, cur_to_norm)
        if cdir and ckey:
            cached_lines = cached(symbol, ckey, norm_to_cur)
            if cached_lines is not None:
                pre_resolved[at] = cached_lines
                continue
        pending.append((at, symbol))

    jobs = _prove_jobs()
    can_parallel = (
        jobs > 1
        and len(pending) > 1
        and Prover is _ORIG_PROVER
        and Prover.__init__ is _ORIG_PROVER_INIT
        and Prover.ask is _ORIG_PROVER_ASK
        and _prove_one_function is _ORIG_PROVE_ONE_FUNCTION
        and refutation is _ORIG_REFUTATION
        and session.EXE == _ORIG_SESSION_EXE
    )
    history_mode = (
        "counts" if isinstance(search, SearchCounts)
        else ("events" if search is not None else None)
    )
    tmp_paths = {at: f"{out}.fn.{at}" for at, _ in pending}
    outcomes = {}

    if can_parallel:
        from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, ThreadPoolExecutor, wait
        n_workers = min(jobs, len(pending))
        use_fork = os.name == "posix" and hasattr(os, "fork") and threading.active_count() == 1
        global _FORK_CTX
        if use_fork:
            import multiprocessing
            _FORK_CTX = (statement_out, efforts, spec, reg_list)
            pool_cm = ProcessPoolExecutor(max_workers=n_workers, mp_context=multiprocessing.get_context("fork"))
        else:
            pool_cm = ThreadPoolExecutor(max_workers=n_workers)
        try:
            with pool_cm as pool:
                fut_to_at = {}
                at_to_fut = {}
                for at, symbol in pending:
                    if use_fork:
                        fut = pool.submit(_fork_prove_worker, (symbol, places_of[symbol], tmp_paths[at], history_mode))
                    else:
                        def _thread_run(sym=symbol, pl=places_of[symbol], tp=tmp_paths[at]):
                            h = (SearchCounts.Attempts() if history_mode == "counts"
                                 else ([] if history_mode == "events" else None))
                            try:
                                sec, fn_runs, fn_len = _prove_one_function(
                                    sym, pl, statement_out, tp, [], (), efforts,
                                    spec, reg_list, history=h,
                                )
                                return ("ok", sec, fn_runs, fn_len, list(h) if h is not None else None)
                            except SystemExit as stop:
                                return ("err", str(stop), list(h) if h is not None else None)
                        fut = pool.submit(_thread_run)
                    fut_to_at[fut] = at
                    at_to_fut[at] = fut
                inflight = set(fut_to_at)
                earliest_err = None
                while inflight:
                    done_futs, inflight = wait(inflight, return_when=FIRST_COMPLETED)
                    for fut in done_futs:
                        at_k = fut_to_at[fut]
                        res = fut.result()
                        outcomes[at_k] = res
                        if res[0] == "err":
                            if earliest_err is None or at_k < earliest_err:
                                earliest_err = at_k
                                for at_j, fut_j in at_to_fut.items():
                                    if at_j > earliest_err and fut_j in inflight:
                                        if fut_j.cancel():
                                            inflight.discard(fut_j)
                    if earliest_err is not None and not any(fut_to_at[f] < earliest_err for f in inflight):
                        for f in list(inflight):
                            if f.cancel():
                                inflight.discard(f)
                        break
        finally:
            if use_fork:
                _FORK_CTX = None
    else:
        for at, symbol in pending:
            hist = record(symbol, 'search')
            try:
                sec, fn_runs, fn_len = _prove_one_function(
                    symbol, places_of[symbol], statement_out, tmp_paths[at], [], (), efforts,
                    spec, reg_list, history=hist,
                )
                outcomes[at] = ("ok", sec, fn_runs, fn_len, None)
            except SystemExit as stop:
                outcomes[at] = ("err", str(stop), None)
                break

    def _cleanup_tmps():
        for tp in tmp_paths.values():
            try:
                if os.path.exists(tp): os.unlink(tp)
            except OSError:
                pass

    done, numbers = [], {}
    try:
        for at, (_obj, symbol) in enumerate(functions):
            later = [s for _, s in functions[at + 1:]]
            if at in pre_resolved:
                lines = pre_resolved[at]
                ckey, _ = cache_keys[at]
                if isinstance(search, SearchCounts):
                    search[symbol].update(order=at, cache_key=ckey)
                record(symbol, 'cache')
                observe(symbol, lines)
                CACHE_STATS["hits"] += 1
                done.extend([f"for {symbol}"] + lines)
                numbers[symbol] = (0, len(lines))
                continue
            ckey, cur_to_norm = cache_keys.get(at, (None, {}))
            if isinstance(search, SearchCounts):
                search[symbol].update(order=at, cache_key=ckey)
            if cdir and ckey:
                CACHE_STATS["misses"] += 1
            res = outcomes[at]
            if can_parallel:
                hist_dst = record(symbol, 'search')
                if hist_dst is not None and res[-1]:
                    hist_dst.extend(res[-1])
            if res[0] == "ok":
                _, sec, fn_runs, fn_len, _ = res
                done.extend(sec)
                numbers[symbol] = (fn_runs, fn_len)
                if sec and sec[0] == f"for {symbol}":
                    if isinstance(search, SearchCounts):
                        observe(symbol, sec[1:])
                    if cdir and ckey:
                        saved = proof_cache.store(cdir, ckey, cur_to_norm, sec[1:])
                        if isinstance(search, SearchCounts):
                            search[symbol]['saved'] = saved
            else:
                err_msg = res[1]
                # Assemble prefix + failing partial proof into `out` so `locate_failure` finds exact PC.
                part_lines = []
                if os.path.exists(tmp_paths[at]):
                    with open(tmp_paths[at], "rb") as _pf:
                        part_lines = records(_pf.read())
                write_records(out, done + part_lines)
                if not collect_all or not later:
                    raise SystemExit(err_msg)
                pre_extra = {}
                for j_at in range(at + 1, len(functions)):
                    if j_at in outcomes:
                        _, sym_j = functions[j_at]
                        pre_extra[sym_j] = (outcomes[j_at], tmp_paths.get(j_at))
                extras = _run_extra_probes(later, pre_outcomes=pre_extra)
                if not extras:
                    raise SystemExit(err_msg)
                raise ProofFailure(err_msg, also=extras)
    finally:
        _cleanup_tmps()
    write_records(out, done)
    return numbers


if __name__ == "__main__":
    raise SystemExit("Use python3 lang/ode_tool.py pack SOURCE --out LIBRARY.o to deliver a proof.")
