#!/usr/bin/env python3
"""Writes what the proof in `lean/` is about: `accord-verify-ode.acc`, the contract of the program, and `Definitions.lean`, which makes a definition of Lean from
each definition in it.

    python3 examples/verifier/core/make_lean.py

The text calls its definitions f0, f1, ..; in Lean they have the names of the specification, after the file each is in: `facts.le` is `le` of
`facts_spec.ode`.
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in ("lang", "proof-core"):
    if str(ROOT / d) not in sys.path:
        sys.path.insert(0, str(ROOT / d))
import ode_canon  # noqa: E402

LEAN = HERE / "lean"
DEFINITIONS = """import InLean
/-!
# What the contract of `./accord-verify-ode` says

Its definitions, made from its text, under the names of the specification: `facts.le` is `le` of `facts_spec.ode`. (`make_lean.py` writes this file.)
-/

namespace OdeVerify

/-! The constants of the specification: names for numbers. -/

{constants}

definitions_of (include_str "accord-verify-ode.acc") "{names}"
{aliases}
end OdeVerify
"""


def names(alias_map):
    """Map source names (`m1__le` -> `facts.le`) for every canonical `fN`/`CN` in `alias_map`."""
    pairs = {src: re.split(r"__|\.", src, maxsplit=1) for src, canon in alias_map.items() if re.fullmatch(r"[fC]\d+", canon)}
    of = {}
    for alias, name in pairs.values(): of.setdefault(alias, set()).add(name)
    defines = {p: set(re.findall(r"(?m)^(?:spec fn|const) (\w+)", p.read_text())) for d in (HERE, ROOT / "examples/gate") for p in sorted(d.glob("*.ode"))}
    file = {alias: min((p for p, has in defines.items() if some <= has), key=lambda p: len(defines[p])).name.removesuffix(".ode").removesuffix("_spec") for alias, some in of.items()}
    return {src: f"{file[alias]}.{name}" for src, (alias, name) in pairs.items()}


def files():
    """The two files, as they have to be now."""
    function = ode_canon.canonicalize_file(str(HERE / "fn_verify.ode"), "ode_verify", target="x86_64", stores=[ROOT / "examples/gate"])
    program = ode_canon.exec_contract_from_lib(function["canonical"])
    text = program["canonical"]
    src_to_lean = names(function["alias_map"])
    by_canon = {}
    for src, fn_canon in function["alias_map"].items():
        if src in src_to_lean and fn_canon in program["alias_map"]:
            by_canon.setdefault(program["alias_map"][fn_canon], []).append(src_to_lean[src])
    for k in by_canon:
        by_canon[k] = sorted(set(by_canon[k]), key=lambda s: (len(s), s))
    const_lines = []
    for c, n in re.findall(r"(?m)^const (C\d+): \w+ = (\d+)$", text):
        for lname in by_canon[c]:
            const_lines.append(f'macro "{lname}" : term => `(({n} : Nat))')
    constants = "\n".join(const_lines)
    pair_items, alias_lines = [], []
    for f in re.findall(r"(?m)^spec fn (f\d+)\(", text):
        lnames = by_canon[f]
        pair_items.append(f"{f} {lnames[0]}")
        for extra in lnames[1:]:
            alias_lines.append(f"abbrev {extra} := {lnames[0]}")
    aliases = ("\n" + "\n".join(alias_lines) + "\n") if alias_lines else ""
    return {LEAN / "accord-verify-ode.acc": text, LEAN / "Definitions.lean": DEFINITIONS.format(constants=constants, names=" ".join(pair_items), aliases=aliases)}


if __name__ == "__main__":
    for path, text in files().items():
        path.write_text(text)
        print(path)
