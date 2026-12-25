#!/usr/bin/env pypy3
"""Work out, from the repository itself, the numbers that the language report prints, into paper/facts.json.

The report (paper/ode.typ) reads that file, so that no such number is typed into its text by hand:
the identifier and length of the example's canonical contract, the rows of the two instruction tables,
and the lines of the Lean files. paper/test_paper.py fails where facts.json is not what this gives.

    pypy3 paper/make_facts.py           writes paper/facts.json
"""
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in ("core", "arm64", "paper", "lang"):
    if str(ROOT / d) not in sys.path:
        sys.path.insert(0, str(ROOT / d))


def model():
    """The Lean files that `odeverify` is made of, and what its theorems speak of: what the machine does and what a contract means."""
    found = ["Main", "Plain", "Trace"]
    for name in found:                      # it grows meanwhile
        text = (ROOT / "proof-core" / f"{name}.lean").read_text(encoding="utf-8")
        found += [m for m in re.findall(r"(?m)^import (\w+)$", text) if m not in found and (ROOT / "proof-core" / f"{m}.lean").exists()]
    return found

# Count the complete Python files needed for a stand-alone `ode audit`.
# The report test runs this inventory with just the verifier binaries.
FRONTEND = [
    "lang/ode_tool.py",
    "lang/ode_audit.py",
    "lang/delivered.py",
    "lang/ode_link.py",
    "lang/ode_canon.py",
    "lang/ode_fit.py",
    "lang/meaning.py",
    "lang/ode2_ocl.py",
    "lang/ode2_parse.py",
    "lang/ode2_proto.py",
    "lang/ode2_type.py",
    "proof-core/statement.py",
    "kcheck/ode.py",
]
AUDIT_FILES = FRONTEND + [
    "proof-core/.lake/build/bin/odeverify",
    "proof-core/verify2-rs/target/release/ode-verify2",
]


def count_lines(path):
    with open(path, "r", encoding="utf-8") as f:
        return sum(1 for _ in f)


def facts():
    import make_figures
    import ode_canon
    import table
    import word

    _, canon = make_figures.all_zero_example()
    quad_path = str(HERE / "examples" / "quad.ode")
    quad_x86 = ode_canon.canonicalize_file(quad_path, contract_name="quad", target="x86_64")
    quad_arm = ode_canon.canonicalize_file(quad_path, contract_name="quad", target="arm64")
    x86_rows = table.read(str(ROOT / "core" / "x86.tab"))
    arm_rows = table.read(word.TABLE)
    agree_txt = (ROOT / "arm64" / "agree" / "CheckMain.lean").read_text(encoding="utf-8")
    arm_proved = len(set(re.findall(r'checkRow\s+table\s+"([^"]+)"', agree_txt)))
    pc = ROOT / "proof-core"
    sound = sorted(p.name for p in pc.glob("Sound*.lean"))
    rust = sorted(p for p in (pc / "verify2-rs" / "src").glob("*.rs") if p.name != "claims.rs")    # (a test, not in the program)
    return {
        "all_zero": {
            "id": canon["contract_id"],
            "canonical_lines": len(canon["canonical"].rstrip("\n").split("\n")),
        },
        "quad": {
            "x86_64_id": quad_x86["contract_id"],
            "arm64_id": quad_arm["contract_id"],
        },
        "tables": {
            "x86_rows": len(x86_rows),
            "x86_rows_run_on_a_processor": sum(1 for r in x86_rows if r.asm != "-"),
            "arm64_rows": len(arm_rows),
            "arm64_rows_proved_agree": arm_proved,
            "arm64_rows_run_on_a_processor": sum(1 for r in arm_rows if r.asm != "-"),
        },
        "frontend": {
            "files": len(FRONTEND),
            "lines": sum(count_lines(ROOT / rel) for rel in FRONTEND),
        },
        "lean": {
            "core_lines": count_lines(pc / "Core.lean"),
            "model_files": len(model()),
            "model_lines": sum(count_lines(pc / f"{m}.lean") for m in model()),
            "sound_files": len(sound),
            "sound_lines": sum(count_lines(pc / s) for s in sound),
        },
        "verify2": {
            "files": len(rust),
            "lines": sum(count_lines(p) for p in rust),
        },
    }


if __name__ == "__main__":
    out = HERE / "facts.json"
    with open(out, "w", encoding="utf-8") as f:
        json.dump(facts(), f, indent=2, sort_keys=True)
        f.write("\n")
    print("Wrote", out)
