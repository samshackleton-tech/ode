#!/usr/bin/env python3
"""Causal regression tests for Crucible 10 Steps 1-2 zero-history audit fixes.

Covers:
  1. `_answer_samebyte` handles contradictory/infeasible facts even when the
     index difference is a nonzero constant (no premature shortcut).
  2. `Prover._solve_from(proof, rep, ...)` resumes from an already-parsed
     Reply without re-asking `ask()` or contextual `init_said` plumbing, and
     `Prover.max_step_depth` / `_step_depth` cleanly separates semantic step
     depth from `len(proof)`.
  3. `ode_tool.after_the_declarations` opens `args.source` once (no `isfile`
     TOCTOU / FIFO skip) and degrades cleanly on `OSError`.
"""
import inspect
import os
import sys
import tempfile
import threading
import types
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "proof-core"))
sys.path.insert(0, os.path.join(ROOT, "lang"))

import prove
import ode_tool


class TestCrucible10AuditFixes(unittest.TestCase):
    def test_01_samebyte_contradictory_facts_constant_diff(self):
        # Contradictory facts: v0 >= 0 and -v0 - 1 >= 0 (i.e. v0 <= -1).
        # Candidate `(v_id=7, diff=1)` is a pure nonzero constant (`diff.c={}`,
        # `diff.k=1`), yet under contradictory facts both `diff <= 0` and
        # `-diff <= 0` are provable by Farkas refutation.
        f1 = prove.parse_row("0 1", False)       # v0 >= 0
        f2 = prove.parse_row("-1 -1", False)     # -v0 - 1 >= 0
        goals = [prove.parse_row("7", False), prove.parse_row("1", False)]
        ans = prove._answer_samebyte([f1, f2], goals)
        self.assertEqual(ans, "t samebyte 7")

    def test_02_solve_from_no_init_said_and_max_step_depth(self):
        sig = inspect.signature(prove.Prover.solve)
        self.assertNotIn("init_said", sig.parameters)
        self.assertTrue(hasattr(prove.Prover, "_solve_from"))
        self.assertTrue(hasattr(prove, "_step_depth"))

        # Check `_step_depth` counts semantic steps only, not pure arithmetic lines.
        self.assertEqual(prove._step_depth(["0 1 2", "1 0 3"]), 0)
        self.assertEqual(prove._step_depth(["t lt", "0 1 2", "q", "k 0", "clear 1"]), 4)

        # Resume `_solve_from` directly from a pre-parsed `shown` Reply without calling `ask`.
        p = prove.Prover("/dev/null", [], "/dev/null")
        self.assertTrue(hasattr(p, "max_step_depth"))
        asks = []
        p.ask = lambda proof: asks.append(proof) or "shown\n"
        rep = prove.parse_reply("shown\n")
        res = p._solve_from(["t held 0"], rep)
        self.assertEqual(res, ["t held 0"])
        self.assertEqual(asks, [])

    def test_03_after_the_declarations_reads_fifo_and_handles_missing(self):
        td = tempfile.mkdtemp(prefix="ode_c10_fifo_")
        try:
            # Missing path returns None cleanly.
            missing_args = types.SimpleNamespace(source=os.path.join(td, "nope.ode"))
            self.assertIsNone(ode_tool.after_the_declarations(missing_args, "nothing to declare"))

            # Readable FIFO (named pipe) must actually be opened and read (not skipped by isfile).
            fifo = os.path.join(td, "src.ode")
            os.mkfifo(fifo)
            writer_done = []

            def _writer():
                with open(fifo, "w", encoding="utf-8") as wf:
                    wf.write("fn f(x: u64) -> u64 { return x }\n")
                writer_done.append(True)

            th = threading.Thread(target=_writer, daemon=True)
            th.start()
            fifo_args = types.SimpleNamespace(source=fifo)
            # Report has no stack declarations so `with_declarations_on_the_stack` returns None,
            # proving `after_the_declarations` opened and drained the FIFO (otherwise writer blocks!).
            res = ode_tool.after_the_declarations(fifo_args, "no declarations here")
            th.join(timeout=5.0)
            self.assertFalse(th.is_alive(), "FIFO writer stayed blocked — after_the_declarations skipped FIFO!")
            self.assertEqual(writer_done, [True])
            self.assertIsNone(res)
        finally:
            try:
                os.unlink(os.path.join(td, "src.ode"))
            except OSError:
                pass
            try:
                os.rmdir(td)
            except OSError:
                pass


if __name__ == "__main__":
    unittest.main()
