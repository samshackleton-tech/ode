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

_IDENT_RE = re.compile(r"(?<![A-Za-z0-9_.])[A-Za-z_][A-Za-z0-9_.]*(?![A-Za-z0-9_.])")
_PLACE_EXPR_PREFIXES = ("fact ", "decreases ", "wrote_pre ", "wrote ", "lane ", "cell ")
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


def _definition_shape(line):
    """Normalize local names before a function chooses its reachable definitions.

    Packing can number the formals of the same definition differently from
    a private source check. A variable, a field and a called definition can
    also share a spelling. Only a (name ...) follows the lexical bindings.
    """
    header, body = line.split(' = ', 1)
    _, _, *formals = header.split()
    expr, = parse_forms(body)

    def render(node, env, depth):
        if isinstance(node, str):
            return node
        head = node[0]
        if head == 'name':
            return f"(name {env.get(node[1], node[1])})"
        if head == 'record':
            fields = [f'({field} {render(v, env, depth)})' for field, v in node[1:]]
            return '(' + ' '.join([head, *fields]) + ')'
        if head in _BINDERS:
            binder, child = _BINDERS[head]
            slot = f'@v{depth}'
            scoped = dict(env)
            scoped[node[binder]] = slot
            parts = [slot if i == binder else render(part, scoped, depth + 1) if i == child
                     else render(part, env, depth) for i, part in enumerate(node)]
        else:
            parts = [render(part, env, depth) for part in node]
        return '(' + ' '.join(parts) + ')'

    args = {name: f'@p{i}' for i, name in enumerate(formals)}
    return f'{len(formals)} = ' + render(expr, args, 0)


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


def _subst_idents(text, mapping):
    if not mapping:
        return text
    return _IDENT_RE.sub(lambda m: mapping.get(m.group(0), m.group(0)), text)


def _extract_params(contract_lines):
    params = []
    for ln in contract_lines:
        if ln.startswith("arg "):
            parts = ln.split()
            if len(parts) >= 2 and parts[1] not in params:
                params.append(parts[1])
    return params


def build_fn_key(inputs, symbol, places_text, table_path):
    """Compute canonical content-addressed key + def/param maps for one function."""
    pieces, fn_blocks, def_lines = inputs
    blk = fn_blocks.get(symbol)
    if blk is None:
        return None, {}, {}

    # 1. Callees referenced by `symbol`'s instructions in order of first appearance.
    callees = []
    callee_set = set()
    for ln in blk["instr"]:
        if not ln.startswith("i "):
            continue
        for tok in _IDENT_RE.findall(ln):
            if tok != symbol and tok in fn_blocks and tok not in callee_set:
                callee_set.add(tok)
                callees.append(tok)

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
    include(_IDENT_RE.findall(places_text or ''))
    for c in callees:
        for ln in fn_blocks[c]["contract"]:
            include(_CALL.findall(ln))
    for name in def_order:  # Visit new definitions as they join the list.
        include(_CALL.findall(def_lines[name]))

    # 3. Deterministic alpha-renaming for symbols, defs, and `symbol`'s own params.
    sym_map = {symbol: "__SELF__"}
    for idx, c in enumerate(callees):
        sym_map[c] = f"__C{idx}__"
    param_list = _extract_params(blk["contract"])
    param_map = {p: f"__P{idx}__" for idx, p in enumerate(param_list)}

    canon_map = {}
    canon_map.update(def_map)
    canon_map.update(sym_map)
    self_contract_map = dict(canon_map)
    self_contract_map.update(param_map)

    parts = ["v3", f"verifier:{_verifier_fingerprint()}", f"table:{os.path.basename(table_path)}"]
    if any(ln.startswith("data ") for ln in blk["instr"]):
        parts.extend(pieces)
    parts.append("SELF_INSTR:")
    for ln in blk["instr"]:
        parts.append(_subst_idents(ln, sym_map))
    parts.append("SELF_CONTRACT:")
    for ln in blk["contract"]:
        parts.append(_subst_idents(ln, self_contract_map))
    parts.append("SELF_PLACES:")
    parts.append(_subst_idents(places_text or "", self_contract_map))
    for idx, c in enumerate(callees):
        c_params = _extract_params(fn_blocks[c]["contract"])
        c_map = dict(canon_map)
        for pidx, cp in enumerate(c_params):
            c_map[cp] = f"__CP{pidx}__"
        parts.append(f"CALLEE_{idx}:")
        for ln in fn_blocks[c]["contract"]:
            parts.append(_subst_idents(ln, c_map))
    parts.append("DEFS:")
    for d in def_order:
        body = _CALL.sub(lambda m: '(call ' + def_map.get(m[1], m[1]), def_lines[d])
        parts.append(f'def {def_map[d]} {body}')

    key = hashlib.sha256("\n".join(parts).encode("utf-8")).hexdigest()[:48]
    cur_to_norm = {}
    cur_to_norm.update(def_map)
    cur_to_norm.update(param_map)
    norm_to_cur = {v: k for k, v in cur_to_norm.items()}
    return key, cur_to_norm, norm_to_cur


def annotations(lines):
    """The claims a producer must retain. Choices about which registers,
    frame slots and marks to carry forward belong to the derivation."""
    fields = ("place ", "join ", "check ", "name ", "slot ") + _PLACE_EXPR_PREFIXES
    return [line for line in lines if line.lstrip(' ').startswith(fields)]


def _remap_proof_lines(lines, mapping):
    if not mapping:
        return list(lines)
    out = []
    for ln in lines:
        if ln.lstrip(' ').startswith(_PLACE_EXPR_PREFIXES):
            out.append(_subst_idents(ln, mapping))
        else:
            out.append(ln)
    return out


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
        if not stat.S_ISREG(st.st_mode) or st.st_size == 0 or st.st_size > _MAX_CACHE_ENTRY_BYTES:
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
    if not norm_lines:
        return None
    fn_lines = _remap_proof_lines(norm_lines, norm_to_cur)
    tmp_path = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", newline="\n", suffix=".proof", delete=False) as tf:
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
    if not cdir or not key or not fn_lines:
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
