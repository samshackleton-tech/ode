#!/usr/bin/env python3
"""Writes `lean/Definitions.lean`: what `ode_verify` does, by its contract, as Lean definitions.

    python3 examples/verifier/core/make_lean.py

`ode export-lean` makes them from the text of the contract, whose hash names the function. That text calls its definitions f0, f1, ..;
here they have the names of the specification, after the file each is in: `facts.le` is `le` of `facts_spec.ode`.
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
import ode_export_lean  # noqa: E402

OUT = HERE / "lean" / "Definitions.lean"


def names(glossary):
    """f42 -> facts.le. The glossary has a definition's name after an alias of its file; a file is known by the names it defines."""
    pairs = {k: re.split(r"__|\.", v, maxsplit=1) for k, v in glossary.items() if re.fullmatch(r"[fC]\d+", k)}
    of = {}
    for alias, name in pairs.values(): of.setdefault(alias, set()).add(name)
    defines = {p: set(re.findall(r"(?m)^(?:spec fn|const) (\w+)", p.read_text())) for d in (HERE, ROOT / "examples/gate") for p in sorted(d.glob("*.ode"))}
    file = {alias: min((p for p, has in defines.items() if some <= has), key=lambda p: len(defines[p])).name.removesuffix(".ode").removesuffix("_spec") for alias, some in of.items()}
    return {k: f"{file[alias]}.{name}" for k, (alias, name) in pairs.items()}


def text():
    r = ode_canon.canonicalize_file(str(HERE / "fn_verify.ode"), "ode_verify", stores=[ROOT / "examples/gate"])
    name = names(r["glossary"])
    lean = ode_export_lean.export_lean_text(r["canonical"], r["contract_id"], namespace="OdeVerify")
    said = re.search(r'(?m)^def accordText : String := ".*"$', lean)        # the contract itself stays as it is
    use = lambda part: re.sub(r"\b[fC]\d+\b", lambda m: name.get(m[0], m[0]), part)
    return use(lean[:said.start()]) + said[0] + use(lean[said.end():])


if __name__ == "__main__":
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(text())
    print(OUT, len(OUT.read_text()))
