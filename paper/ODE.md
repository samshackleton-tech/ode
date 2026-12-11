# Ode: Native Machine Code Checked Against a Canonical Contract

The language report is [`ODE.pdf`](ODE.pdf) (Ode 2.0, December 2026).

This page is only a pointer. The report has one source, [`ode.typ`](ode.typ), so that no second copy of
its text can drift from the first.

How the report is made:

- `pypy3 paper/render-paper.py` makes [`facts.json`](facts.json) (numbers worked out from the repository),
  the figures in [`figures/`](figures/), and `ODE.pdf` (with [Typst](https://typst.app)).
- The listings in the report are read from files that the tests compile and verify:
  [`examples/all_zero.ode`](examples/all_zero.ode), [`examples/all_zero_hl.ode`](examples/all_zero_hl.ode),
  [`examples/weighted_sum.ode`](examples/weighted_sum.ode), [`examples/quad.ode`](examples/quad.ode),
  and [`../std/xxh64.ode`](../std/xxh64.ode).
- `pypy3 paper/test_paper.py` checks that the facts are current and, where the verifier is built,
  that the report's examples are verified for both processors with the sizes the report prints.
- `pypy3 paper/cold_edit.py paper/ODE.pdf` sends the rendered pages, and nothing else, to an editor
  that has not seen the project.
