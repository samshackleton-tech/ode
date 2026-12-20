#!/usr/bin/env python3
"""Content-addressed per-function proof cache for Alice (`prove.py`).

This cache holds producer work only, not evidence for an object audit:
  1. Every cache hit is immediately verified by `odeprove --locate --only <sym>`
     before Alice accepts it.
  2. `pack_bundle` still runs full end-to-end verification (`odeverify` and/or
     independent Rust `ode-verify2`) on the library and its embedded proof.
"""
import hashlib
import os
import re
import stat
import subprocess
import tempfile

from statement import parse_forms, proof_body, records, record_text
from ode_canon import place_references, remap_places, remap_proof_field

_PLACE_EXPR_PREFIXES = ("fact ", "decreases ", "wrote_pre ", "wrote ", "mut ", "lane ", "cell ")
_MAX_CACHE_ENTRY_BYTES = 2 * 1024 * 1024
_HERE = os.path.dirname(os.path.abspath(__file__))
_VERIFY_BIN = os.path.join(_HERE, ".lake", "build", "bin", "odeverify")
_VERIFIER_FP_CACHE = {}


def _verifier_fingerprint():
    """Return a content fingerprint of the active `odeverify` binary so rebuilding the
    verifier automatically invalidates stale cached proof fragments."""
    try:
        st = os.stat(_VERIFY_BIN)
        sig = (st.st_mtime_ns, st.st_size)
        cached = _VERIFIER_FP_CACHE.get(_VERIFY_BIN)
        if cached and cached[0] == sig:
            return cached[1]
        h = hashlib.sha256()
        with open(_VERIFY_BIN, "rb") as f:
            while True:
                chunk = f.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
        dig = h.hexdigest()[:32]
        _VERIFIER_FP_CACHE[_VERIFY_BIN] = (sig, dig)
        return dig
    except OSError:
        return "no-bin"


def cache_dir():
    """Return active cache directory path, or None if disabled (`ODE_PROOF_CACHE=0` or empty)."""
    env = os.environ.get("ODE_PROOF_CACHE")
    if env is not None:
        v = env.strip()
        return None if (not v or v == "0") else os.path.abspath(v)
    return os.path.join(os.path.expanduser("~"), ".cache", "ode", "fn_proofs")


# Binder position and the one child in its scope, in statement.sexp.
_BINDERS = {'let': (1, 3), 'each': (2, 1), 'thenumber': (2, 5), 'thepower': (2, 3)}
_CALL = re.compile(r'\(call ([^ ()]+)')


def _term(node, env, depth):
    if isinstance(node, str):
        return node
    head = node[0]
    if head == 'name':
        return f"(name {env.get(node[1], node[1])})"
    if head == 'record':
        fields = [f'({field} {_term(v, env, depth)})' for field, v in node[1:]]
        return '(' + ' '.join([head, *fields]) + ')'
    if head in _BINDERS:
        binder, child = _BINDERS[head]
        slot = f'@v{depth}'
        scoped = dict(env)
        scoped[node[binder]] = slot
        parts = [slot if i == binder else _term(part, scoped, depth + 1) if i == child
                 else _term(part, env, depth) for i, part in enumerate(node)]
    else:
        parts = [_term(part, env, depth) for part in node]
    return '(' + ' '.join(parts) + ')'


def _definition_shape(line):
    """Only (name ...) follows a lexical binding, not a field or call."""
    header, body = line.split(' = ', 1)
    _, _, *formals = header.split()
    expr, = parse_forms(body)
    args = {name: f'@p{i}' for i, name in enumerate(formals)}
    return f'{len(formals)} = ' + _term(expr, args, 0)


def key_inputs(stmt_lines):
    """Index the statement once for all primary and diagnostic attempts."""
    pieces, fn_blocks, def_lines = [], {}, {}
    cur_fn = None
    for raw in stmt_lines:
        if raw.startswith("piece "):
            pieces.append(raw)
        elif raw.startswith("fn "):
            cur_fn = raw[3:].strip()
            fn_blocks[cur_fn] = {"instr": [], "contract": []}
        elif raw.startswith("def "):
            cur_fn = None
            name = raw[4:].split(" ", 1)[0].strip()
            def_lines[name] = _definition_shape(raw)
        elif cur_fn is not None:
            if raw.startswith(("machine ", "data ", "i ")):
                fn_blocks[cur_fn]["instr"].append(raw)
            else:
                fn_blocks[cur_fn]["contract"].append(raw)
    return pieces, fn_blocks, def_lines


# A symbol occurs only as the operand of a call or a tail branch. A
# function called i or arm64 does not name a record or a machine.
_BRANCH = re.compile(r'(i \d+ \d+ (?:needs=\S+ )?\.(?:call|jmp|bl|b) )(\S+)')


def _params(lines):
    names = (line.split()[1] for line in lines if line.startswith('arg '))
    return {name: f'__P{i}__' for i, name in enumerate(names)}


def _contract_line(line, defs, params):
    """Bind only argument slots. In 'arg out out 8' the second out is a permission."""
    head, sep, expressions = line.partition('(')
    fields = head.split()
    tag = fields[0]
    if tag == 'arg':
        slots = (1, 3)  # name and optional slice length
    elif tag in ('below', 'mbelow', 'rbelow', 'outbelow', 'atleast', 'align',
                 'ensures', 'ensuresw', 'fndecreases', 'valspec'):
        slots = (1,)
    elif tag in ('lanes', 'disjoint'):
        slots = (1, 2)
    elif tag in ('needsif', 'stackbits', 'stacklin'):
        slots = (2,)
    elif tag in ('hidden', 'resultdep'):
        slots = range(1, len(fields))
    elif tag == 'linpre':
        slots = range(2, len(fields), 2)
    else:
        slots = ()
    for i in slots:
        if i < len(fields):
            fields[i] = params.get(fields[i], fields[i])
    if sep:
        env = params
        if tag == 'valspec':
            env = {**params, fields[2]: '@index'}
            fields[2] = '@index'
        for expr in parse_forms(sep + expressions):
            fields.append(_CALL.sub(lambda m: '(call ' + defs.get(m[1], m[1]), _term(expr, env, 0)))
    return ' '.join(fields)


def build_fn_key(inputs, symbol, places_text, table_path):
    """Compute canonical content-addressed key + def/param maps for one function."""
    pieces, fn_blocks, def_lines = inputs
    blk = fn_blocks.get(symbol)
    if blk is None:
        return None, {}, {}

    # 1. Callees referenced by `symbol`'s instructions in order of first appearance.
    sym_map = {symbol: '__SELF__'}
    callees = []
    instructions = []
    for line in blk['instr']:
        m = _BRANCH.fullmatch(line)
        if m and m[2] in fn_blocks:
            if m[2] not in sym_map:
                sym_map[m[2]] = f'__C{len(callees)}__'
                callees.append(m[2])
            line = m[1] + sym_map[m[2]]
        instructions.append(line)

    # 2. Transitive reachable `def`s in deterministic order of first appearance.
    def_order = []
    def_map = {}

    def include(names):
        for name in names:
            if name in def_lines and name not in def_map:
                def_map[name] = f'__D{len(def_order)}__'
                def_order.append(name)

    for ln in blk["contract"]:
        include(_CALL.findall(ln))
    # A constant can occur without parentheses. A directive like `fact`
    # is never a reference to the author's definition of the same name.
    params = _params(blk['contract'])
    values = dict(params)
    for name, call in place_references(places_text or ''):
        if call:
            include([name])
        elif name not in params and def_lines.get(name, '').startswith('0 = '):
            include([name])
            values[name] = def_map[name]
    for c in callees:
        for ln in fn_blocks[c]["contract"]:
            include(_CALL.findall(ln))
    for name in def_order:  # Visit new definitions as they join the list.
        include(_CALL.findall(def_lines[name]))

    # Keep definitions, arguments and machine symbols in separate maps.
    parts = ['v5', f'verifier:{_verifier_fingerprint()}', f'table:{os.path.basename(table_path)}']
    if any(ln.startswith('data ') for ln in instructions):
        parts.extend(pieces)
    parts.extend(['SELF_INSTR:', *instructions, 'SELF_CONTRACT:'])
    parts.extend(_contract_line(ln, def_map, params) for ln in blk['contract'])
    parts.extend(['SELF_PLACES:', remap_places(places_text or '', def_map, values)])
    for idx, c in enumerate(callees):
        contract = fn_blocks[c]['contract']
        args = _params(contract)
        parts.append(f'CALLEE_{idx}:')
        parts.extend(_contract_line(ln, def_map, args) for ln in contract)
    parts.append("DEFS:")
    for d in def_order:
        body = _CALL.sub(lambda m: '(call ' + def_map.get(m[1], m[1]), def_lines[d])
        parts.append(f'def {def_map[d]} {body}')

    key = hashlib.sha256("\n".join(parts).encode("utf-8")).hexdigest()[:48]
    maps = (def_map, values)
    return key, maps, tuple({v: k for k, v in m.items()} for m in maps)


def annotations(lines):
    """The claims a producer must retain. Choices about which registers,
    frame slots and marks to carry forward belong to the derivation."""
    fields = ("place ", "join ", "check ", "name ", "slot ") + _PLACE_EXPR_PREFIXES
    out = []
    for line in lines:
        s = line.lstrip(' ')
        if s.startswith(fields):
            if s.startswith("mut ") and line.endswith(" quiet"):
                line = line[:-len(" quiet")]
            out.append(line)
    return out


def _remap_proof_lines(lines, mapping):
    if not mapping:
        return list(lines)
    return [remap_proof_field(ln, *mapping) if ln.lstrip(' ').startswith(_PLACE_EXPR_PREFIXES) else ln
            for ln in lines]


def lookup_verified(cdir, key, norm_to_cur, odeprove_bin, table_path, statement_out, symbol):
    """Return verified proof lines (excluding `for <symbol>`) on verified hit, else None."""
    if not cdir or not key:
        return None
    path = os.path.join(cdir, f"{key}.proof")
    fd = None
    try:
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
        fd = os.open(path, flags)
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_size > _MAX_CACHE_ENTRY_BYTES:
            return None
        with os.fdopen(fd, "rb") as f:
            fd = None
            # --only checks one named section, not any sections after it.
            norm_lines = proof_body(records(f.read()))
    except (OSError, ValueError):
        return None
    finally:
        if fd is not None:
            try:
                os.close(fd)
            except OSError:
                pass
    # A tail call can need just `for f`, with no extra records. Replay
    # the complete section below even when the stored fragment is empty.
    fn_lines = _remap_proof_lines(norm_lines, norm_to_cur)
    tmp_path = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", dir=cdir, encoding="utf-8", newline="\n", suffix=".proof", delete=False) as tf:
            tmp_path = tf.name
            tf.write(record_text([f"for {symbol}", *fn_lines]))
        res = subprocess.run(
            [odeprove_bin, "--locate", "--only", symbol, table_path, statement_out, tmp_path],
            capture_output=True, text=True, errors="replace",
        )
        if res.returncode == 0 and res.stdout.strip() == "shown":
            return fn_lines
    except OSError:
        return None
    finally:
        if tmp_path:
            try:
                os.unlink(tmp_path)
            except OSError:
                pass
    return None


def store(cdir, key, cur_to_norm, fn_lines):
    """Atomically store alpha-normalized proof lines. Report whether a write completed."""
    if not cdir or not key:
        return False
    tmp_path = None
    try:
        os.makedirs(cdir, mode=0o700, exist_ok=True)
        text = record_text(proof_body(_remap_proof_lines(fn_lines, cur_to_norm)))
        dst_path = os.path.join(cdir, f"{key}.proof")
        with tempfile.NamedTemporaryFile(
            mode="w", encoding="utf-8", newline="\n", dir=cdir, prefix=f".{key}.", suffix=".tmp", delete=False
        ) as tf:
            tmp_path = tf.name
            tf.write(text)
        os.chmod(tmp_path, 0o600)
        os.replace(tmp_path, dst_path)
        tmp_path = None
        return True
    except OSError:
        return False
    finally:
        if tmp_path is not None:
            try:
                os.unlink(tmp_path)
            except OSError:
                pass
