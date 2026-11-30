"""What comes after the declarations of a register report: `ode pack` says it with the report.

A function with more values alive than its machine has registers is refused, with the declarations to write
`stack(MACHINE) ` before (`lang/test_no_register.py`). The coder then spent a turn on writing them, and only
the next turn showed what was behind them: in the suite `hl-default-v20`, 33 rounds of 19 cells ended at such
a report. `ode pack` now also packs the source with those declarations in place, in a directory of its own,
and says with the report what that gives: that the source is shown, or where its proof stops. What is tested:

- the source of the report with the declarations written is the one the coder would write by hand;
- where that source is shown, `ode pack` says so after the report, still refuses the source it was given (the
  compiler puts nothing on the stack by itself), and writes no object and no proof;
- where its proof stops, what `ode pack` adds is word for word what it says of the source with the
  declarations written by hand;
- where the report gives no checked declarations (the stack has no room; a line that already has `stack`), or
  the source is not refused for a register, nothing is added;
- where two functions each have a set of declarations, both are written (also where the function packed has
  its body written for one machine, as a contract with a `requires` for one machine has it);
- a declaration is the one of that name on that line, whichever of `let` and `var` the source has there;
- where the compiler stops at something else once the declarations are written (a call of a specification's
  `def`, which is looked at after the registers), that is said, in the words `ode pack` has for the source
  with the declarations written by hand; a refusal that the report has already is not said twice;
- a fault of the tool in the second packing is said in one line, and the report stays;
- code that is wrong behind the registers: the counterexample is said, as `ode pack` says it of the source
  with the declarations written by hand;
- the function packed the second time is the one that was asked for, not the last of the source;
- a file the source names by `use` is found by the second packing where the first finds it: in a `--store`
  directory, and beside the source;
- a call of a `def` is refused with the way to write it: a `fn` whose contract `returns` it;
- on x86-64 and, with more variables, on AArch64.
"""
import contextlib
import io
import os
import shutil
import sys
import tempfile
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
if os.path.join(ROOT, "proof-core") not in sys.path:
    sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import ode_audit
import ode_tool
import ode_unified
import test_no_register as nr

X86 = "x86_64"
AHEAD = "  with these declarations written, and nothing else changed, "
SHOWN = AHEAD + "the source is shown (odeverify, verify2)"
STOPS = AHEAD + "the source compiles, and the proof then stops here:\n"
NEXT = AHEAD + "the compiler stops next at:\n"
A_DEF = ("t.ode: `f` calls `twice`, which is a specification `def`: the code calls only `fn`s. "
         "Write a `fn` that computes it, with a contract that `returns twice(...)`, and call that")
TWICE = "def twice(x) { x + x }\n"
PICK = """inline fn pick(v: u64) -> u64 {
    if v < 5 { return 1 }
    return 2
}
"""


def with_pick(n=16):
    """A function whose least used variable is a `let` that holds what an `inline fn` with two `return`s gives."""
    decl = "".join(f"    var a{k} := x + {k}\n" for k in range(1, n + 1))
    decl += "".join(f"    a{k} := a{k} + {j}\n" for j in (1, 2, 3) for k in range(1, n + 1))
    ret = " + ".join(f"(a{k} - a{k})" for k in range(1, n + 1))
    return PICK + f"""fn f(x: u64) -> u64
    requires x <= 10
    returns x
    trace depends on x
{{
    let t := pick(x)
{decl}    return x + (t - t) + {ret}
}}
"""


def calls_a_def(n=16):
    """`sixteen` with a call of a specification's `def` in it."""
    text = TWICE + nr.sixteen(n=n).replace("    return x + ", "    let q := twice(x)\n    return x + (q - q) + ")
    assert "twice(x)" in text
    return text


def many(n, requires="    requires x <= 10\n"):
    """A function with `n` variables alive at its `return`; without the `requires` its sums are not shown not to wrap."""
    return nr.sixteen(n=n).replace("    requires x <= 10\n", requires)


class AfterTheDeclarations(unittest.TestCase):
    maxDiff = None

    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_ahead_test_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, text, arch, tag, entry="f", beside=None, store=None):
        """(`ode pack`'s exit code, what it printed, what it said on the error stream, the files it wrote).
        `beside`: the text of a file `lib.ode` to put in the directory of the source; `store`: a `--store` directory."""
        d = os.path.join(self.td, tag + "_" + arch)
        os.makedirs(d)
        src = os.path.join(d, "t.ode")
        for path, what in ((src, text), (os.path.join(d, "lib.ode"), beside)):
            if what is not None:
                with open(path, "w", encoding="utf-8") as f:
                    f.write(what)
        out, err, argv = io.StringIO(), io.StringIO(), sys.argv
        sys.argv = ["ode", "pack", src, "--c-abi", "--fn", entry, "--target", arch, "--verifier", "both",
                    "--out", os.path.join(d, "t.o"), "--proof", os.path.join(d, "t.proof")] + (["--store", store] if store else [])
        try:
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = ode_tool._cli()
        finally:
            sys.argv = argv
        return rc, out.getvalue().replace(d + os.sep, ""), err.getvalue().replace(d + os.sep, ""), sorted(os.listdir(d))

    def test_01_the_source_with_the_declarations_written(self):
        text = many(16)
        report = nr.said(text, X86, "f")
        declarations = nr.recipes(report)["f"]
        self.assertEqual(len(declarations), 16 + 1 - nr.X86_REGISTERS)
        self.assertEqual(ode_tool.with_declarations_on_the_stack(text, report), nr.moved(text, declarations))
        # no checked declarations in what is said: nothing to write
        self.assertIsNone(ode_tool.with_declarations_on_the_stack(text, "t.ode: line 3: unknown variable `y`"))
        self.assertIsNone(ode_tool.with_declarations_on_the_stack(text, report.replace("(checked by lowering it so):", "make room for it:")))
        # a declaration that is not on its line as the report has it, or a line past the end, or one that has `stack` already
        line, arch, role, name = declarations[0]
        for other in (report.replace(f"line {line}: `stack({arch}) {role} {name}`", f"line {line}: `stack({arch}) {role} {name}x`"),
                      report.replace(f"line {line}: `stack({arch}) {role} {name}`", f"line 999: `stack({arch}) {role} {name}`")):
            self.assertNotEqual(other, report)
            self.assertIsNone(ode_tool.with_declarations_on_the_stack(text, other))
        self.assertIsNone(ode_tool.with_declarations_on_the_stack(nr.moved(text, declarations[:1]), report))

    def test_02_shown_with_them_is_said_and_the_source_stays_refused(self):
        for arch, n in ((X86, 16), ("arm64", 26)):
            text = many(n)
            report = nr.said(text, arch, "f")
            self.assertIn(nr.NO_REGISTER, report, arch)
            rc, out, err, files = self.pack(text, arch, "shown")
            self.assertEqual((rc, out, files), (2, "", ["t.ode"]), arch)
            self.assertEqual(err, "ode: " + report + "\n" + SHOWN + "\n", arch)
            # and so it is: the declarations written by hand
            rc, out, err, files = self.pack(nr.moved(text, nr.recipes(report)["f"]), arch, "by_hand")
            self.assertEqual((rc, err, files), (0, "", ["t.o", "t.ode", "t.proof"]), arch)
            self.assertIn("VERDICT:           shown", out, arch)

    def test_03_where_the_proof_then_stops_is_said_as_of_the_source_written_by_hand(self):
        for arch, n in ((X86, 16), ("arm64", 26)):
            text = many(n, requires="")
            report = nr.said(text, arch, "f")
            self.assertIn(nr.NO_REGISTER, report, arch)
            rc, out, err, files = self.pack(text, arch, "stops")
            self.assertEqual((rc, out, files), (2, "", ["t.ode"]), arch)
            self.assertTrue(err.startswith("ode: " + report + "\n" + STOPS), f"{arch}: {err[-600:]}")
            ahead = err[len("ode: " + report + "\n" + STOPS):]
            # what the proof stops at: a sum that may wrap, at the first of the variables
            self.assertIn("need entail (arithmetic fact not shown", ahead, arch)
            self.assertIn("refused in f (t.ode:5, pc ", ahead, arch)
            # word for word what `ode pack` prints of the source with the declarations written by hand
            rc, out, err, _ = self.pack(nr.moved(text, nr.recipes(report)["f"]), arch, "stops_by_hand")
            self.assertEqual((rc, err), (1, ""), arch)
            self.assertEqual(ahead, out, arch)

    def test_04_nothing_is_added_where_there_is_nothing_to_add(self):
        # the contract's stack has no room for the variables: the report gives no declarations to write
        text = nr.sixteen(stack="    stack 0\n")
        report = nr.said(text, X86, "f")
        self.assertIn("its stack has no room for that many", report)
        self.assertNotIn("(checked by lowering it so)", report)
        rc, out, err, files = self.pack(text, X86, "no_room")
        self.assertEqual((rc, out, err, files), (2, "", "ode: " + report + "\n", ["t.ode"]))
        # a refusal that is not about registers
        other = many(4).replace("    return x + ", "    return y + ")
        report = nr.said(other, X86, "f")
        self.assertIn("unknown variable `y`", report)
        rc, out, err, files = self.pack(other, X86, "other")
        self.assertEqual((rc, out, files), (2, "", ["t.ode"]))
        self.assertTrue(err.startswith("ode: " + report + "\n"), err)
        self.assertNotIn(AHEAD, err)
        # a source that has registers for all: packed as before
        rc, out, err, files = self.pack(many(4), X86, "fits")
        self.assertEqual((rc, err, files), (0, "", ["t.o", "t.ode", "t.proof"]))
        self.assertNotIn(AHEAD, out)

    def test_05_the_declarations_of_two_functions(self):
        calls = nr.two(nr.body(14), nr.body(13, "b"), second_calls_first=True)
        for text in (calls, nr.one_machine(calls, "top")):
            report = nr.said(text, X86, "top")
            sets = nr.recipes(report)
            self.assertEqual(sorted(sets), ["one", "top"])
            self.assertEqual(ode_tool.with_declarations_on_the_stack(text, report), nr.moved(text, sets["one"] + sets["top"]))
            rc, out, err, files = self.pack(text, X86, "two" + str(text.count("for x86_64")), entry="top")
            self.assertEqual((rc, out, files), (2, "", ["t.ode"]))
            self.assertEqual(err, "ode: " + report + "\n" + SHOWN + "\n")

    def test_06_a_declaration_is_the_one_of_that_name_on_that_line(self):
        text = with_pick()
        report = nr.said(text, X86, "f")
        declarations = nr.recipes(report)["f"]
        at = nr.at(text, "let t := pick(x)")
        self.assertIn(at, [d[0] for d in declarations], report)
        self.assertEqual([d[3] for d in declarations if d[0] == at], ["t"])
        # each of the lines begins with its declaration: what is to be written is the line with `stack` before it
        lines = text.split("\n")
        for line, arch, _, name in declarations:
            self.assertRegex(lines[line - 1], rf"^    (let|var) {name} := ")
            lines[line - 1] = f"    stack({arch}) " + lines[line - 1].strip()
        by_hand = "\n".join(lines)
        self.assertIn("\n    stack(x86_64) let t := pick(x)\n", by_hand)
        self.assertEqual(ode_tool.with_declarations_on_the_stack(text, report), by_hand)
        self.assertIsNone(nr.said(by_hand, X86, "f"))
        rc, out, err, files = self.pack(text, X86, "pick")
        self.assertEqual((rc, out, files), (2, "", ["t.ode"]))
        self.assertEqual(err, "ode: " + report + "\n" + SHOWN + "\n")
        rc, out, err, files = self.pack(by_hand, X86, "pick_by_hand")
        self.assertEqual((rc, err, files), (0, "", ["t.o", "t.ode", "t.proof"]))

    def test_07_where_the_compiler_stops_next_is_said_once(self):
        # a call of a specification's `def` is looked at after the registers: the report does not have it
        text = calls_a_def()
        report = nr.said(text, X86, "f")
        self.assertIn(nr.NO_REGISTER, report)
        self.assertNotIn("twice", report)
        rc, out, err, files = self.pack(text, X86, "def")
        self.assertEqual((rc, out, files), (2, "", ["t.ode"]))
        self.assertEqual(err, "ode: " + report + "\n" + NEXT + A_DEF + "\n")
        # the words `ode pack` has for the source with the declarations written by hand, and for one that fits
        for tag, other in (("def_by_hand", nr.moved(text, nr.recipes(report)["f"])), ("def_alone", calls_a_def(n=3))):
            rc, out, err, files = self.pack(other, X86, tag)
            self.assertEqual((rc, out, err, files), (2, "", "ode: " + A_DEF + "\n", ["t.ode"]), tag)
        self.assertNotIn("inline fn", A_DEF)
        # a refusal that the report has already (another function's) is not said twice
        mixed = nr.two(nr.body(13), nr.body(9, "b", extra="    let p := b1 * b2\n"))
        report = nr.said(mixed, X86, "top")
        self.assertEqual(sorted(nr.recipes(report)), ["one"])
        self.assertIn("\n\nalso, in fn `top`:\n", report)
        rc, out, err, files = self.pack(mixed, X86, "mixed", entry="top")
        self.assertEqual((rc, out, err, files), (2, "", "ode: " + report + "\n", ["t.ode"]))

    def test_08_a_fault_of_the_second_packing_does_not_take_the_report_away(self):
        text = many(16)
        report = nr.said(text, X86, "f")
        real, seen = ode_audit.pack_verified, []

        def faulty(what):
            def pack_verified(src, *args, **kwargs):
                second = os.path.basename(os.path.dirname(src)).startswith("ode_ahead_")
                seen.append(second)
                if second:
                    raise what
                return real(src, *args, **kwargs)
            return pack_verified

        for k, (what, said) in enumerate(((RuntimeError("no such thing\nand more"), "RuntimeError: no such thing"),
                                          (SystemExit("ode: decode error in `f`"), "SystemExit: ode: decode error in `f`"))):
            del seen[:]
            with mock.patch.object(ode_audit, "pack_verified", faulty(what)):
                rc, out, err, files = self.pack(text, X86, f"fault{k}")
            self.assertEqual(seen, [False, True])
            self.assertEqual((rc, out, files), (2, "", ["t.ode"]))
            self.assertEqual(err, "ode: " + report + f"\n  (what comes after these declarations was not worked out: {said})\n")

    def test_09_a_file_named_by_use_is_found_where_the_first_packing_finds_it(self):
        lib = "fn good(x: u64) -> u64\n    requires x <= 10\n    returns x\n    trace depends on x\n{\n    return x\n}\n"
        store = os.path.join(self.td, "a_store")
        os.makedirs(store)
        with open(os.path.join(store, "lib.ode"), "w", encoding="utf-8") as f:
            f.write(lib)
        text = f'use lib = "{ode_unified.module_hash_file(os.path.join(store, "lib.ode"))}"\n' + many(16)
        # (without the file the source is not read at all)
        rc, out, err, files = self.pack(text, X86, "use_nowhere")
        self.assertEqual((rc, out, files), (2, "", ["t.ode"]))
        self.assertIn("module digest not found", err)
        self.assertNotIn(nr.NO_REGISTER, err)
        for tag, beside, where, files_then in (("use_store", None, store, ["t.ode"]), ("use_beside", lib, None, ["lib.ode", "t.ode"])):
            rc, out, err, files = self.pack(text, X86, tag, beside=beside, store=where)
            self.assertEqual((rc, out, files), (2, "", files_then), tag)
            self.assertIn(nr.NO_REGISTER, err, tag)
            self.assertTrue(err.endswith("\n" + SHOWN + "\n"), f"{tag}: {err[-400:]}")

    def test_10_a_counterexample_behind_the_registers_is_said(self):
        wrong = many(16).replace("    return x + ", "    return x + 1 + ")
        self.assertNotEqual(wrong, many(16))
        report = nr.said(wrong, X86, "f")
        rc, out, err, files = self.pack(wrong, X86, "wrong")
        self.assertEqual((rc, out, files), (2, "", ["t.ode"]))
        self.assertTrue(err.startswith("ode: " + report + "\n" + STOPS), err[-600:])
        ahead = err[len("ode: " + report + "\n" + STOPS):]
        self.assertEqual(ahead.split("\n")[:7], [
            "refused in f:",
            "  refused with a proof: concrete execution disagrees with contract (return value in rax disagrees with contract)",
            "counterexample (f, FALSE on probe #1):",
            "  why:      return value in rax disagrees with contract",
            "  input:    x=0",
            "  expected: 0",
            "  actual:   1"])
        rc, out, err, _ = self.pack(nr.moved(wrong, nr.recipes(report)["f"]), X86, "wrong_by_hand")
        self.assertEqual((rc, err), (1, ""))
        self.assertEqual(ahead, out)

    def test_11_the_function_asked_for_is_the_one_packed_again(self):
        # `one` has variables without a register; `top`, the last function of the source, is wrong
        head, sep, tail = nr.two(nr.body(14), nr.body(3, "b")).rpartition("    return x + ")
        text = head + "    return x + 1 + " + tail
        report = nr.said(text, X86, "one")
        self.assertEqual(sorted(nr.recipes(report)), ["one"])
        rc, out, err, files = self.pack(text, X86, "asked_one", entry="one")
        self.assertEqual((rc, out, err, files), (2, "", "ode: " + report + "\n" + SHOWN + "\n", ["t.ode"]))
        rc, out, err, files = self.pack(text, X86, "asked_top", entry="top")
        self.assertEqual((rc, out, files), (2, "", ["t.ode"]))
        self.assertTrue(err.startswith("ode: " + report + "\n" + STOPS + "refused in top:\n"), err[-600:])


if __name__ == "__main__":
    unittest.main()
