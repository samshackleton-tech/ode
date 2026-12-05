#!/usr/bin/env python3
"""Hash-pinned composable contracted library loader for Ode (`use alias = "<52-char-contract-id>"`).

Resolves a 52-char BLAKE3-256 contract digest to an audited ELF64 `.o` + `.proof`
pair for the active target architecture, verifies it via `ode_audit.audit_binary`
before accepting anything, and extracts:
  - prefixed canonical spec definitions (`const`/`def`/`layout`/`sequence`/`kind`)
    and entry contract directly from `.ode.ocl` (zero library `.ode` source needed);
  - prefixed internal helper contracts from `=== ode-helpers ===`;
  - symbol-prefixed ELF64 bytes (`merge_elf_objects`) and per-function pre-verified
    proof lines ready to splice into an outer bundle verified end-to-end by Bob.
"""
import os
import re
import stat
import tempfile

import ode_audit
import ode_canon

_REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_STD_DIR = os.path.join(_REPO_ROOT, "std")

_OBJ_INDEX_CACHE = {}   # (abs_path, mtime_ns, size) -> (target, contract_id) | None
_AUDIT_OK_CACHE = {}    # (obj_b3, proof_b3, contract_id, verifier) -> True

_TOP_DECL_RE = re.compile(
    r"^(const|def|sequence|layout|kind|lemma|machine|contract)\b(?:\s+([A-Za-z_][A-Za-z0-9_]*))?"
)


def default_stores(extra_stores=()):
    """Return store directories with repo `std/` appended as a read-only hash-matched fallback."""
    out = []
    for d in (extra_stores or ()):
        if d:
            ad = os.path.abspath(d)
            if ad not in out:
                out.append(ad)
    if os.path.isdir(_STD_DIR) and _STD_DIR not in out:
        out.append(_STD_DIR)
    return out


def norm_target(target):
    if not target:
        return None
    t = target.strip().lower()
    if t in ("x86_64", "x86-64", "amd64"):
        return "x86_64"
    if t in ("arm64", "aarch64"):
        return "arm64"
    return t


def _elf_target_to_arch(elf_target):
    return "x86_64" if elf_target == "x86-64" else elf_target


def _inspect_obj(fp):
    """Return `(arch, contract_id)` for a valid Ode `.o` with embedded `.ode.ocl`, else None."""
    try:
        st = os.stat(fp)
    except OSError:
        return None
    if not stat.S_ISREG(st.st_mode) or st.st_size < 64:
        return None
    ckey = (fp, st.st_mtime_ns, st.st_size)
    if ckey in _OBJ_INDEX_CACHE:
        return _OBJ_INDEX_CACHE[ckey]
    res = None
    try:
        with open(fp, "rb") as f:
            raw = f.read()
        if raw[:4] == b"\x7fELF":
            elf = ode_audit.parse_elf64(raw)
            ocl_secs = elf["by_name"].get(".ode.ocl", [])
            if len(ocl_secs) == 1:
                cid = ode_canon.blake3_b32(ocl_secs[0]["body"])
                res = (_elf_target_to_arch(elf["target"]), cid)
    except Exception:
        res = None
    if len(_OBJ_INDEX_CACHE) >= 4096:
        _OBJ_INDEX_CACHE.clear()
    _OBJ_INDEX_CACHE[ckey] = res
    return res


def find_compiled_lib(digest, search_dirs, target):
    """Locate `(obj_path, proof_path)` matching `(norm_target(target), digest)` in `search_dirs`.

    Directory precedence always wins over filename preference: within each store directory,
    canonical filenames (`<digest>.<arch>.o`, `<digest>.o`) are tried before scanning `*.o`.
    """
    want_arch = norm_target(target)
    if not want_arch:
        return None
    for d in search_dirs:
        if not os.path.isdir(d):
            continue
        tried = set()
        for cand_name in (f"{digest}.{want_arch}.o", f"{digest}.o"):
            tried.add(cand_name)
            op = os.path.join(d, cand_name)
            pp = op[:-2] + ".proof"
            if os.path.isfile(op) and os.path.isfile(pp):
                info = _inspect_obj(op)
                if info is not None and info[0] == want_arch and info[1] == digest:
                    return op, pp
        for entry in sorted(os.listdir(d)):
            if not entry.endswith(".o") or entry in tried:
                continue
            op = os.path.join(d, entry)
            pp = op[:-2] + ".proof"
            if not os.path.isfile(pp):
                continue
            info = _inspect_obj(op)
            if info is not None and info[0] == want_arch and info[1] == digest:
                return op, pp
    return None


def _split_top_blocks(text):
    """Split canonical `.ocl` or helper spec text into `[(kind, name_or_None, raw_block)]`."""
    lines = text.splitlines()
    blocks = []
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        if not s or s.startswith("//"):
            i += 1
            continue
        m = _TOP_DECL_RE.match(s)
        if not m:
            raise ValueError(f"unexpected top-level line in contracted library: {lines[i]!r}")
        kind, name = m.group(1), m.group(2)
        if kind == "const":
            buf = [lines[i]]
            bal = lines[i].count("[") - lines[i].count("]") + lines[i].count("{") - lines[i].count("}")
            i += 1
            while i < len(lines) and bal > 0:
                buf.append(lines[i])
                bal += lines[i].count("[") - lines[i].count("]") + lines[i].count("{") - lines[i].count("}")
                i += 1
            blocks.append((kind, name, "\n".join(buf)))
            continue
        buf = [lines[i]]
        depth = lines[i].count("{") - lines[i].count("}")
        seen_open = "{" in lines[i]
        i += 1
        while i < len(lines) and (not seen_open or depth > 0):
            buf.append(lines[i])
            if "{" in lines[i]:
                seen_open = True
            depth += lines[i].count("{") - lines[i].count("}")
            i += 1
        blocks.append((kind, name, "\n".join(buf)))
    return blocks


def _rewrite_words(text, name_map):
    if not name_map:
        return text
    keys = sorted(name_map.keys(), key=len, reverse=True)
    # Skip member access `.N` while still rewriting compact range upper bounds `0..N`.
    pat = re.compile(
        r"(?<![A-Za-z0-9_])(?<!(?<!\.)\.)(" + "|".join(re.escape(k) for k in keys) + r")(?![A-Za-z0-9_])"
    )
    return pat.sub(lambda m: name_map[m.group(1)], text)


def _extract_contract_parts(raw_contract):
    """Parse `contract (params) { clauses }` -> `(params_text, clauses_text)`."""
    m = re.match(r"^\s*contract\s*(?:[A-Za-z_]\w*\s*)?\(([^)]*)\)\s*\{(.*)\}\s*$", raw_contract, re.S)
    if not m:
        raise ValueError(f"malformed contract block in `.ode.ocl`: {raw_contract[:120]!r}")
    return m.group(1).strip(), m.group(2).strip()


def _semantic_param_names(params_text, drop_names=()):
    """Return ordered parameter names omitting buffer-length params (`L` in `buf: L bytes`)
    and any explicitly dropped parameter names (such as an `ensures <out> = ...` target)."""
    drop_set = set(drop_names)
    parsed = []
    len_params = set()
    for p in params_text.split(","):
        if ":" not in p:
            continue
        nm, ty = p.split(":", 1)
        nm, ty = nm.strip(), ty.strip()
        is_out = bool(re.match(r"^out\b", ty))
        m_len = re.match(r"^(?:out\s+|inout\s+)?([A-Za-z_][A-Za-z0-9_]*)\s+bytes\b", ty)
        if m_len:
            len_params.add(m_len.group(1))
        parsed.append((nm, is_out))
    return [nm for nm, is_out in parsed if nm not in len_params and nm not in drop_set and not is_out]


def _detect_spec_alias(params_text, clauses_text, top_names):
    """Return top-level postcondition `def` name ONLY when the entire postcondition
    expression is a direct call `f(p0, ..., pk)` forwarding ALL semantic input parameters
    in exact order (omitting only buffer-length parameters and, for `ensures`, output buffers).

    Otherwise returns `None` so `load_compiled_lib` synthesizes a faithful wrapper `def <prefix>spec`.
    """
    def _direct_callee(expr_str, expected_args):
        mc = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*\(([^()]*)\)", expr_str.strip())
        if not (mc and mc.group(1) in top_names):
            return None
        args = [a.strip() for a in mc.group(2).split(",") if a.strip()]
        if args and args == expected_args:
            return mc.group(1)
        return None

    m_ret = re.search(r"(?m)^\s*returns\s+(.+)$", clauses_text)
    if m_ret:
        ret_expr = re.sub(r"\s+below\s+\d+\s*$", "", m_ret.group(1).strip()).strip()
        return _direct_callee(ret_expr, _semantic_param_names(params_text))
    m_ens = re.search(r"(?m)^\s*ensures\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)$", clauses_text)
    if m_ens:
        return _direct_callee(m_ens.group(2), _semantic_param_names(params_text, drop_names=(m_ens.group(1),)))
    return None


def _split_proof_by_sym(raw_proof):
    """Parse `for <sym>` blocks into `{sym: [lines_excluding_for_header]}`."""
    blocks = {}
    cur = None
    for ln in raw_proof.splitlines():
        m = re.fullmatch(r"for (\S+)", ln.strip())
        if m:
            cur = m.group(1)
            blocks[cur] = []
        elif cur is not None:
            blocks[cur].append(ln)
    return blocks


def remap_proof_lines_for_top(lines, top_map, const_names=()):
    """Remap `(call NAME ...)` and top-level `(name CONST)` in one function's proof lines."""
    if not top_map:
        return list(lines)
    const_set = set(const_names)

    def repl_call(m):
        nm = m.group(1)
        if nm in top_map:
            return "(call " + top_map[nm]
        if "." in nm:
            head, tail = nm.split(".", 1)
            if head in top_map:
                return "(call " + top_map[head] + "." + tail
        return m.group(0)

    def repl_const(m):
        nm = m.group(1)
        if nm in const_set and nm in top_map:
            return "(name " + top_map[nm] + ")"
        return m.group(0)

    out = []
    for ln in lines:
        if "(" in ln:
            ln = re.sub(r"\(call ([A-Za-z_][A-Za-z0-9_.]*)", repl_call, ln)
            if const_set:
                ln = re.sub(r"\(name ([A-Za-z_][A-Za-z0-9_]*)\)", repl_const, ln)
        out.append(ln)
    return out


def load_compiled_lib(digest, search_dirs, target, prefix, verifier="odeverify"):
    """Audit and load a compiled contracted library matching `(target, digest)`.

    Raises `ValueError` if found but failing audit/integrity checks; returns `None` if absent.
    """
    found = find_compiled_lib(digest, search_dirs, target)
    if found is None:
        return None
    obj_path, proof_path = found
    with open(obj_path, "rb") as f:
        obj_bytes = f.read()
    with open(proof_path, "r", encoding="utf-8") as f:
        proof_text = f.read()

    # Fail closed on the EXACT captured byte snapshot (no TOCTOU re-read from store).
    want_arch = norm_target(target)
    elf = ode_audit.parse_elf64(obj_bytes)
    elf_target = elf["target"]
    if _elf_target_to_arch(elf_target) != want_arch:
        raise ValueError(
            f"contracted library `{obj_path}` target `{elf_target}` does not match `{target}`"
        )
    ocl_secs = elf["by_name"].get(".ode.ocl", [])
    if len(ocl_secs) != 1:
        raise ValueError(f"contracted library `{obj_path}` lacks a unique `.ode.ocl` section")
    ocl_text = ocl_secs[0]["body"].decode("utf-8")
    if ode_canon.blake3_b32(ocl_text.encode("utf-8")) != digest:
        raise ValueError(f"contracted library `{obj_path}` `.ode.ocl` digest mismatch")

    audit_key = (
        ode_canon.blake3_b32(obj_bytes),
        ode_canon.blake3_b32(proof_text.encode("utf-8")),
        want_arch,
        digest,
        verifier,
    )
    if audit_key not in _AUDIT_OK_CACHE:
        with tempfile.TemporaryDirectory(prefix="ode_lib_snap_") as snap_dir:
            snap_obj = os.path.join(snap_dir, "lib.o")
            snap_proof = os.path.join(snap_dir, "lib.proof")
            with open(snap_obj, "wb") as f:
                f.write(obj_bytes)
            with open(snap_proof, "w", encoding="utf-8") as f:
                f.write(proof_text)
            res = ode_audit.audit_binary(
                snap_obj, snap_proof, expect_contract=digest, verifier=verifier,
            )
        if res.get("verdict") != "shown":
            errs = "; ".join(res.get("errors") or ("verdict != shown",))
            raise ValueError(
                f"imported contracted library `{digest}` (`{obj_path}`) refused by audit: {errs}"
            )
        _AUDIT_OK_CACHE[audit_key] = True

    order, helper_spec, raw_proof = ode_audit.split_proof_bundle(proof_text)
    export_sym = f"ode_{digest}"
    orig_order = list(order) if order else [export_sym]
    if orig_order[-1] != export_sym:
        raise ValueError(f"contracted library `{proof_path}` order does not end with `{export_sym}`")

    # Symbol rename map: `h0 -> b1__h0`, ..., `ode_<digest> -> b1__entry`.
    entry_sym = f"{prefix}entry"
    sym_rename = {}
    for s in orig_order[:-1]:
        sym_rename[s] = f"{prefix}{s}"
    sym_rename[export_sym] = entry_sym
    sym_order = [sym_rename[s] for s in orig_order]

    # Parse `.ode.ocl` and `helper_spec` top-level declarations.
    ocl_blocks = _split_top_blocks(ocl_text)
    helper_blocks = _split_top_blocks(helper_spec) if helper_spec.strip() else []

    top_map = {}
    const_names = set()
    entry_contract_raw = None
    for kind, name, raw in ocl_blocks:
        if kind == "contract":
            entry_contract_raw = raw
        elif name:
            top_map[name] = f"{prefix}{name}"
            if kind == "const":
                const_names.add(name)
    for kind, name, raw in helper_blocks:
        if kind != "contract" and name and name not in top_map:
            top_map[name] = f"{prefix}{name}"
            if kind == "const":
                const_names.add(name)
    if entry_contract_raw is None:
        raise ValueError(f"contracted library `{obj_path}` `.ode.ocl` lacks a `contract` block")

    spec_defs = []
    for kind, name, raw in ocl_blocks:
        if kind != "contract":
            spec_defs.append(_rewrite_words(raw, top_map))
    helper_contracts = []
    for kind, name, raw in helper_blocks:
        if kind == "contract":
            if name not in sym_rename:
                raise ValueError(f"helper contract `{name}` absent from `{proof_path}` order")
            # Rename contract symbol and top-level spec names without renaming params.
            rew = _rewrite_words(raw, top_map)
            rew = re.sub(
                r"^(\s*contract\s+)" + re.escape(name) + r"\b",
                r"\1" + sym_rename[name],
                rew,
                count=1,
            )
            helper_contracts.append((sym_rename[name], rew))
        else:
            spec_defs.append(_rewrite_words(raw, top_map))

    params_raw, clauses_raw = _extract_contract_parts(entry_contract_raw)
    spec_alias = _detect_spec_alias(params_raw, clauses_raw, top_map)
    params_text = _rewrite_words(params_raw, top_map)
    clauses_text = _rewrite_words(clauses_raw, top_map)

    exports = dict(top_map)
    if spec_alias:
        exports["spec"] = top_map[spec_alias]
    else:
        # Synthesize `alias.spec(a0, ...)` from `returns <expr> [below N]` or `ensures out = <expr>`
        # (including nullary returns, compound expressions, omitted params, and permuted args).
        m_ret = re.search(r"(?m)^\s*returns\s+(.+)$", clauses_text)
        m_ens = None if m_ret else re.search(r"(?m)^\s*ensures\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)$", clauses_text)
        if m_ret:
            ret_expr = re.sub(r"\s+below\s+\d+\s*$", "", m_ret.group(1).strip()).strip()
            pnames = [p.split(":", 1)[0].strip() for p in params_text.split(",") if ":" in p]
            if ret_expr and not re.search(r"\bresult\b", ret_expr):
                spec_fn_name = f"{prefix}spec"
                spec_defs.append(f"def {spec_fn_name}({', '.join(pnames)}) {{\n    {ret_expr}\n}}")
                exports["spec"] = spec_fn_name
        elif m_ens:
            ens_expr = m_ens.group(2).strip()
            pnames = _semantic_param_names(params_text, drop_names=(m_ens.group(1),))
            if ens_expr and not re.search(r"\bresult\b", ens_expr):
                spec_fn_name = f"{prefix}spec"
                spec_defs.append(f"def {spec_fn_name}({', '.join(pnames)}) {{\n    {ens_expr}\n}}")
                exports["spec"] = spec_fn_name

    # Pre-prefix ELF64 symbols so multiple imported libraries never collide on `h0..hN`.
    prefixed_elf = ode_audit.merge_elf_objects(
        [obj_bytes], elf_target, sym_rename, entry_sym,
    )

    # Split and remap per-function proof lines into `b{k}__*` namespace.
    raw_by_sym = _split_proof_by_sym(raw_proof)
    prebuilt_proofs = {}
    for orig_s in orig_order:
        if orig_s not in raw_by_sym:
            raise ValueError(f"contracted library `{proof_path}` lacks `for {orig_s}` proof block")
        prebuilt_proofs[sym_rename[orig_s]] = remap_proof_lines_for_top(
            raw_by_sym[orig_s], top_map, const_names=const_names,
        )

    return {
        "digest": digest,
        "target": norm_target(target),
        "prefix": prefix,
        "obj_path": obj_path,
        "proof_path": proof_path,
        "prefixed_elf": prefixed_elf,
        "entry_sym": entry_sym,
        "sym_order": sym_order,
        "spec_defs": spec_defs,
        "helper_contracts": helper_contracts,
        "entry_params_text": params_text,
        "entry_clauses_text": clauses_text,
        "exports": exports,
        "prebuilt_proofs": prebuilt_proofs,
        "const_names": {top_map[c] for c in const_names},
    }
