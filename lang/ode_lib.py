#!/usr/bin/env python3
"""Where modules are looked up, and how a packed object is taken apart to be a part of another."""
import os
import re

import ode_audit
import statement
import ode_canon

_REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_STD_DIR = os.path.join(_REPO_ROOT, "std")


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


def part(raw, prefix, provided, definitions):
    """An object that `pack` wrote, taken apart to be a part of another: its code, contracts, definitions and proofs, under
    names that begin with `prefix`. Nothing here is relied on: the object that is made of the parts is verified.

    `provided`: {contract's symbol: (the name of the function that keeps it, the names of the contract's definitions)}, for
    the functions that this one calls and has not. `definitions`: the text of those there are already; one that says the
    same is not made again.
    """
    elf = ode_audit.parse_elf64(raw)
    text = elf["by_name"][ode_audit.CONTRACT_SECTION][0]["body"].decode("utf-8")
    export = ode_canon.accord_symbol(ode_canon.blake3_b32(text.encode("utf-8")))
    order, helper_spec, raw_proof = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
    order = list(order or [export])
    if order[-1] != export:
        raise ValueError(f"its proof is not about {export}")

    # What its definitions are called: those of its own contract and helpers, and those of the contracts it relies on.
    spec = ode_canon.bind_symbol(text, export) + "\n" + helper_spec
    calls = {name: provided[name] for name in ode_audit.needed(elf)}
    given = ode_audit.assumed({name: calls[name][2] for name in calls}, spec)
    names, _ = ode_audit.match_definitions(spec, definitions, prefix)
    consts, specs, contracts = ode_canon._parse_ocl_ast(spec)
    names |= {name: f"{prefix}_{name}" for name in consts}
    new = [ode_canon._format_decl_ode2(d, top_map=names) for n, d in (consts | specs).items() if names[n] == f"{prefix}_{n}"]
    top_map = dict(names)
    for name, (_, theirs) in given.items():
        top_map.update((here, calls[name][1][f]) for f, here in theirs.items() if here not in names)

    symbols = {name: f"{prefix}_{name}" for name in order[:-1]} | {export: f"{prefix}_entry"}
    code = ode_audit.merge_elf_objects([raw], elf["target"], symbols | {name: calls[name][0] for name in calls}, symbols[export])
    blocks = proof_blocks(raw_proof)
    records = [line for name in order
               for line in ["for " + symbols[name], *remap_proof_lines_for_top(blocks[name], top_map, consts)]]
    return {
        "export": export,
        "target": elf["target"],
        "elf": ode_audit.append_elf_section(code, ode_audit.PROOF_SECTION, statement.record_text(records).encode()),
        "order": [symbols[name] for name in order],
        "definitions": new,
        "contracts": [ode_canon._format_decl_ode2(contracts[name], symbols[name], names) for name in order],
        "provides": (symbols[export], {f: names[f] for f in ode_canon._parse_ocl_ast(text)[1]}, text),
    }
