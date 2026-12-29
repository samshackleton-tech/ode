#!/usr/bin/env pypy3
"""Make the language reports and the quickstart: the facts, the figures, then ODE.pdf, quickstart.pdf, and ACCORD-REPORT.pdf with Typst.

    pypy3 paper/render-paper.py

Their listings are read by Typst from the files the tests compile (paper/examples/ and two files
of proof-core/), so the repository's root is given to Typst as the root it may read from.
"""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def main() -> None:
    subprocess.run([sys.executable, str(HERE / "make_facts.py")], check=True)
    subprocess.run([sys.executable, str(HERE / "make_figures.py")], check=True)
    for source, dest in (("ode.typ", "ODE.pdf"), ("quickstart.typ", "quickstart.pdf"), ("accord-report.typ", "ACCORD-REPORT.pdf")):
        subprocess.run(["typst", "compile", "--root", str(ROOT), str(HERE / source), str(HERE / dest)], check=True)
        size = (HERE / dest).stat().st_size
        assert (HERE / dest).read_bytes()[:5] == b"%PDF-", f"not a PDF: {dest}"
        print(f"Rendered {dest} ({size} bytes)")


if __name__ == "__main__":
    main()
