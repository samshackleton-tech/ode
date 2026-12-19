#!/usr/bin/env python3
"""Locate an ELF64 library by its canonical contract and target architecture.

Audit the entire snapshot before preparing its definitions, contracts,
code and proof steps for composition. Its only evidence is .accord.proof.
"""
import os
import re
import stat
import tempfile

import ode_audit
import statement
import ode_canon

_REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_STD_DIR = os.path.join(_REPO_ROOT, "std")

_OBJ_INDEX_CACHE = {}   # (abs_path, mtime_ns, size) -> (target, contract_id) | None
_AUDIT_OK_CACHE = {}    # (obj_b3, target, contract_id, verifier) -> True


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
    """Return `(arch, contract_id)` for a valid `.o` with embedded `.accord`, else None."""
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
            ocl_secs = elf["by_name"].get(ode_audit.CONTRACT_SECTION, [])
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
    """Locate the object matching `(norm_target(target), digest)` in `search_dirs`.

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
            if _inspect_obj(op) == (want_arch, digest):
                return op
        for entry in sorted(os.listdir(d)):
            if not entry.endswith(".o") or entry in tried:
                continue
            op = os.path.join(d, entry)
            if _inspect_obj(op) == (want_arch, digest):
                return op
    return None


def proof_blocks(raw_proof):
    """Parse `for <sym>` blocks into `{sym: [lines_excluding_for_header]}`."""
    blocks = {}
    cur = None
    for ln in statement.records(raw_proof):
        m = re.fullmatch(r' *for +([^ ]+) *', ln)
        if m:
            cur = m.group(1)
            if cur in blocks:
                raise ValueError(f"duplicate proof section for {cur}")
            blocks[cur] = []
        elif cur is not None:
            blocks[cur].append(ln)
        elif ln.strip(' '):
            raise ValueError("proof record before the first function")
    return blocks


def remap_proof_lines_for_top(lines, top_map, const_names=()):
    """Remap `(call NAME ...)` and top-level `(name CONST)` in one function's proof lines."""
    names = {nm: top_map[nm] for nm in const_names if nm in top_map}
    return [ode_canon.remap_proof_expr(line, top_map, names) for line in lines]


def load_compiled_lib(digest, search_dirs, target, prefix, verifier="odeverify"):
    """Audit and load a compiled contracted library matching `(target, digest)`.

    Raises `ValueError` if found but failing audit/integrity checks; returns `None` if absent.
    """
    obj_path = find_compiled_lib(digest, search_dirs, target)
    if obj_path is None:
        return None
    with open(obj_path, "rb") as f:
        obj_bytes = f.read()

    # Fail closed on the EXACT captured byte snapshot (no TOCTOU re-read from store).
    want_arch = norm_target(target)
    elf = ode_audit.parse_elf64(obj_bytes)
    elf_target = elf["target"]
    if _elf_target_to_arch(elf_target) != want_arch:
        raise ValueError(
            f"contracted library `{obj_path}` target `{elf_target}` does not match `{target}`"
        )
    ocl_secs = elf["by_name"].get(ode_audit.CONTRACT_SECTION, [])
    if len(ocl_secs) != 1:
        raise ValueError(f"contracted library `{obj_path}` lacks a unique `{ode_audit.CONTRACT_SECTION}` section")
    ocl_text = ocl_secs[0]["body"].decode("utf-8")
    if ode_canon.blake3_b32(ocl_text.encode("utf-8")) != digest:
        raise ValueError(f"contracted library `{obj_path}` `{ode_audit.CONTRACT_SECTION}` digest mismatch")

    audit_key = (
        ode_canon.blake3_b32(obj_bytes),
        want_arch,
        digest,
        verifier,
    )
    if audit_key not in _AUDIT_OK_CACHE:
        with tempfile.TemporaryDirectory(prefix="ode_lib_snap_") as snap_dir:
            snap_obj = os.path.join(snap_dir, "lib.o")
            with open(snap_obj, "wb") as f:
                f.write(obj_bytes)
            res = ode_audit.audit_binary(snap_obj, expect_contract=digest, verifier=verifier)
        if res.get("verdict") != "shown":
            errs = "; ".join(res.get("errors") or ("verdict != shown",))
            raise ValueError(
                f"imported contracted library `{digest}` (`{obj_path}`) refused by audit: {errs}"
            )
        _AUDIT_OK_CACHE[audit_key] = True

    order, helper_spec, raw_proof = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
    export_sym = f"accord_{digest}"
    orig_order = list(order) if order else [export_sym]
    if orig_order[-1] != export_sym:
        raise ValueError(f"contracted library `{obj_path}` order does not end with `{export_sym}`")

    # Symbol rename map: `h0 -> b1__h0`, ..., `accord_<digest> -> b1__entry`.
    entry_sym = f"{prefix}entry"
    sym_rename = {}
    for s in orig_order[:-1]:
        sym_rename[s] = f"{prefix}{s}"
    sym_rename[export_sym] = entry_sym
    sym_order = [sym_rename[s] for s in orig_order]

    # Use the same typed syntax and name binding as the packer. In particular,
    # a return type is part of the contract, not text to drop after the ')'.
    consts, specs, contracts = ode_canon._parse_ocl_ast(ocl_text + "\n" + helper_spec)
    entry = contracts.pop(ode_canon._SENTINEL)
    if set(contracts) != set(orig_order[:-1]):
        raise ValueError(f"helper contracts disagree with the order in {obj_path}")
    top_map = {name: prefix + name for name in (*consts, *specs)}
    const_names = set(consts)
    render = ode_canon._format_decl_ode2
    spec_defs = [render(item, top_map=top_map) for item in (*consts.values(), *specs.values())]
    helper_contracts = [(sym_rename[name], render(contracts[name], sym_rename[name], top_map))
                        for name in orig_order[:-1]]
    entry_contract = render(entry, entry_sym, top_map)

    # Pre-prefix ELF64 symbols so multiple imported libraries never collide on `h0..hN`.
    prefixed_elf = ode_audit.merge_elf_objects(
        [obj_bytes], elf_target, sym_rename, entry_sym,
    )

    # During composition the names and evidence travel with their own code.
    raw_by_sym = proof_blocks(raw_proof)
    records = []
    for orig_s in orig_order:
        records.append("for " + sym_rename[orig_s])
        records.extend(remap_proof_lines_for_top(raw_by_sym[orig_s], top_map, const_names))
    prefixed_elf = ode_audit.append_elf_section(
        prefixed_elf, ode_audit.PROOF_SECTION, statement.record_text(records).encode())

    return {
        "digest": digest,
        "target": norm_target(target),
        "prefix": prefix,
        "obj_path": obj_path,
        "prefixed_elf": prefixed_elf,
        "entry_sym": entry_sym,
        "sym_order": sym_order,
        "spec_defs": spec_defs,
        "helper_contracts": helper_contracts,
        "entry_contract": entry_contract,
        "exports": top_map,
        "const_names": {top_map[c] for c in const_names},
    }
