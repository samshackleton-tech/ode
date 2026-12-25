#!/usr/bin/env python3
"""Writes what the proof in `lean/` is about: `ode-verify.acc`, the contract of the program, and `Definitions.lean`, which makes a definition of Lean from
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
# What the contract of `./ode-verify` says

Its definitions, made from its text, under the names of the specification: `facts.le` is `le` of `facts_spec.ode`. (`make_lean.py` writes this file.)
-/

namespace OdeVerify

/-! The constants of the specification: names for numbers. -/

{constants}

definitions_of (include_str "ode-verify.acc") "{names}"

end OdeVerify
"""


def names(glossary):
    """f42 -> facts.le. The glossary has a definition's name after an alias of its file; a file is known by the names it defines."""
    pairs = {k: re.split(r"__|\.", v, maxsplit=1) for k, v in glossary.items() if re.fullmatch(r"[fC]\d+", k)}
    of = {}
    for alias, name in pairs.values(): of.setdefault(alias, set()).add(name)
    defines = {p: set(re.findall(r"(?m)^(?:spec fn|const) (\w+)", p.read_text())) for d in (HERE, ROOT / "examples/gate") for p in sorted(d.glob("*.ode"))}
    file = {alias: min((p for p, has in defines.items() if some <= has), key=lambda p: len(defines[p])).name.removesuffix(".ode").removesuffix("_spec") for alias, some in of.items()}
    return {k: f"{file[alias]}.{name}" for k, (alias, name) in pairs.items()}


def files():
    """The two files, as they have to be now."""
    function = ode_canon.canonicalize_file(str(HERE / "fn_verify.ode"), "ode_verify", stores=[ROOT / "examples/gate"])
    program = ode_canon.exec_contract_from_lib(function["canonical"])
    text, known = program["canonical"], names(function["glossary"])
    name = {k: known[v] for k, v in program["glossary"].items() if v in known}
    constants = "\n".join(f'macro "{name[c]}" : term => `(({n} : Nat))' for c, n in re.findall(r"(?m)^const (C\d+): \w+ = (\d+)$", text))
    pairs = " ".join(f"{f} {name[f]}" for f in re.findall(r"(?m)^spec fn (f\d+)\(", text))
    return {LEAN / "ode-verify.acc": text, LEAN / "Definitions.lean": DEFINITIONS.format(constants=constants, names=pairs)}


if __name__ == "__main__":
    for path, text in files().items():
        path.write_text(text)
        print(path)
