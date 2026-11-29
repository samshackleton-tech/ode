"""Hints for a refusal about the trace where a helper function is part of it.

A `fn` lets none of its arguments show in the trace unless its contract says `trace depends on ...`; and a
caller of a function whose contract says so may pass, for the arguments named, only values that may show.
Two refusals follow from this, and each one's hint is tested by doing what it says, on x86-64 and AArch64:

- inside a function that another one calls, a jump or an address depends on an argument its contract does not
  name: the hint names the function and the clause to write (its number arguments first; a `bytes` argument
  when the numbers are named and it is still refused), and following the hints the source is `shown`;
- at a call, what is passed for an argument the callee's contract names depends on what the caller keeps out
  of the trace: the hint names the callee and its clause, and both ways it gives are shown to work;
- for a function nobody calls (the entry), whose contract is not the writer's to widen, the hint is the
  general one, as before.
"""
import os
import re
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
if os.path.join(ROOT, "proof-core") not in sys.path:
    sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import ode_audit
import ode_tool

ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")
JUMP = "a jump on a flag that may depend on values kept out of the trace"
ADDRESS = "an address may depend on values kept out of the trace"
AT_CALL = "something the called function's contract requires to stay out of the trace may depend on values kept out of the trace"

DEFS = """\
def step(x) { if x < 10 then x + 1 else x }
def pick(t, k) { t[k % 4] }
def low(t, k) { if t[k % 4] < 10 then 1 else 0 }
def far(p, d) { if d < 8 then p + d else p }
"""
# A helper with a jump on its argument. CLAUSE is its `trace depends on` line, or nothing.
BUMP = """\
fn bump(x: u64) -> u64
    requires x <= 1000
    returns step(x)
CLAUSE{
    if x < 10 { return x + 1 }
    return x
}
"""
BUMP_NO_JUMP = """\
fn bump(x: u64) -> u64
    requires x <= 1000
    returns step(x)
{
    return select(x < 10, x + 1, x)
}
"""
# A helper with a jump on its second argument; its contract may name the first only.
FAR = """\
fn far_fn(p: u64, d: u64) -> u64
    requires p <= 1000, d <= 1000
    returns far(p, d)
CLAUSE{
    if d < 8 { return p + d }
    return p
}
"""
# A helper that reads a byte at a place worked out from its argument.
PICK = """\
fn pick_fn(t: n bytes, n: u64, k: u64) -> u64
    requires n >= 4, n <= 64, k <= 1000
    returns pick(t, k)
CLAUSE{
    let at: u64 := k & 3
    return t[at]
}
"""
# A helper with a jump on a byte it reads.
LOW = """\
fn low_fn(t: n bytes, n: u64, k: u64) -> u64
    requires n >= 4, n <= 64, k <= 1000
    returns low(t, k)
CLAUSE{
    let at: u64 := k & 3
    if t[at] < 10 { return 1 }
    return 0
}
"""
# Callers. Each of the first four lets show what it passes; the last two keep the bytes of `buf` out of the trace.
TOP_SHOWS = """\
fn top(a: u64) -> u64
    requires a <= 1000
    returns step(a)
    trace depends on a
{
    return bump(a)
}
"""
TOP_FAR = """\
fn top(a: u64, b: u64) -> u64
    requires a <= 1000, b <= 1000
    returns far(a, b)
    trace depends on a, b
{
    return far_fn(a, b)
}
"""
TOP_PICK = """\
fn top(t: n bytes, n: u64, k: u64) -> u64
    requires n >= 4, n <= 64, k <= 1000
    returns pick(t, k)
    trace depends on n, k
{
    return pick_fn(t, n, k)
}
"""
TOP_LOW = """\
fn top(t: n bytes, n: u64, k: u64) -> u64
    requires n >= 4, n <= 64, k <= 1000
    returns low(t, k)
    trace depends on t, n, k
{
    return low_fn(t, n, k)
}
"""
TOP_KEEPS_TAIL = """\
fn top(buf: n bytes, n: u64) -> u64
    requires n >= 1, n <= 64
    returns step(buf[0])
    trace depends on n
{
    let c: u64 := buf[0]
    return bump(c)
}
"""
TOP_KEEPS_CALL = TOP_KEEPS_TAIL.replace("    return bump(c)\n", "    let r: u64 := bump(c)\n    return r\n")


def helper(text, clause):
    return text.replace("CLAUSE", f"    {clause}\n" if clause else "")


class TraceHintTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_trace_hints_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, text, arch, tag):
        src = os.path.join(self.td, f"{tag}.ode")
        with open(src, "w") as f:
            f.write(text)
        return ode_audit.pack_verified(src, None, os.path.join(self.td, f"{tag}_{arch}.o"), os.path.join(self.td, f"{tag}_{arch}.proof"),
                                       fn_name="top", target=arch, c_abi=True, verifier="both")

    def shown(self, text, arch, tag):
        res = self.pack(text, arch, tag)
        self.assertEqual(res["verdict"], "shown", f"{tag} ({arch}): {res}")
        for v in VERIFIERS:
            self.assertTrue(res["verifiers"][v]["ok"], f"{tag} ({arch}): {v}")

    def refusal(self, text, arch, tag):
        """(the function refused in, the verifier's reason, the one hint) of a source that is not shown."""
        with self.assertRaises(ode_audit.PackProofError, msg=tag) as ctx:
            self.pack(text, arch, tag)
        exc = ctx.exception
        by_sym = {exc.fn_sym: exc.info} if (exc.fn_sym and exc.info) else {}
        diag, _ = ode_tool.format_source_diagnostic(by_sym, exc.pc, exc.fn_sym, exc.reason, target=exc.target,
                                                    contract=exc.contract, spec_text=exc.spec_text)
        hints = [l.strip() for l in diag.splitlines() if l.strip().startswith("hint:")]
        self.assertEqual(len(hints), 1, diag)
        return exc.fn_sym, str(exc.reason), hints[0]

    def test_01_a_helper_that_names_no_argument(self):
        for name, text, top, fn, params, why in [
            ("a jump", BUMP, TOP_SHOWS, "bump", "x", JUMP),
            ("a jump on the second of two", FAR, TOP_FAR, "far_fn", "p, d", JUMP),
            ("an address", PICK, TOP_PICK, "pick_fn", "n, k", ADDRESS),       # its numbers; the bytes of `t` need not show
        ]:
            bad = DEFS + helper(text, "") + top
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    where, reason, hint = self.refusal(bad, arch, "names_none")
                    self.assertEqual(where, fn)
                    self.assertIn(why, reason)
                    self.assertIn(f"`fn {fn}` has no `trace depends on` clause", hint)
                    said = re.findall(r"`(trace depends on [^`]+)`", hint)
                    self.assertEqual(said, [f"trace depends on {params}"], hint)
                    # doing what it says: the clause, in the helper's contract
                    fixed = DEFS + helper(text, said[0]) + top
                    self.assertNotEqual(fixed, bad)
                    self.shown(fixed, arch, "names_none_fixed")

    def test_02_a_helper_that_names_some_arguments_and_not_the_one_the_jump_is_on(self):
        bad = DEFS + helper(FAR, "trace depends on p") + TOP_FAR
        for arch in ARCHES:
            with self.subTest(arch=arch):
                where, reason, hint = self.refusal(bad, arch, "names_some")
                self.assertEqual(where, "far_fn")
                self.assertIn(JUMP, reason)
                self.assertIn("`fn far_fn`'s contract says `trace depends on p`, which does not name `d`", hint)
                said = re.findall(r"`(trace depends on [^`]+)`", hint)
                self.assertEqual(said, ["trace depends on p", "trace depends on p, d"], hint)
                fixed = DEFS + helper(FAR, said[-1]) + TOP_FAR
                self.shown(fixed, arch, "names_some_fixed")

    def test_06_the_hints_followed_one_after_the_other(self):
        # a jump on a byte the helper reads: first its numbers are named, then (refused again) the bytes
        text = DEFS + helper(LOW, "") + TOP_LOW
        rounds = []
        for arch in ARCHES:
            cur, n = text, 0
            while True:
                try:
                    self.shown(cur, arch, f"rounds_{n}")
                    break
                except ode_audit.PackProofError:
                    pass
                where, reason, hint = self.refusal(cur, arch, f"rounds_{n}")
                self.assertEqual(where, "low_fn")
                said = re.findall(r"`(trace depends on [^`]+)`", hint)
                self.assertTrue(said, hint)
                nxt = DEFS + helper(LOW, said[-1]) + TOP_LOW
                self.assertNotEqual(nxt, cur, hint)                          # each hint gives something new to write
                rounds.append((arch, [w for w in (ADDRESS, JUMP, AT_CALL) if w in reason], said[-1]))
                cur, n = nxt, n + 1
                self.assertLessEqual(n, 2, rounds)
        want = [(a, [why], c) for a in ARCHES for why, c in ((ADDRESS, "trace depends on n, k"), (JUMP, "trace depends on t, n, k"))]
        self.assertEqual(rounds, want)

    def test_03_a_caller_that_passes_what_it_keeps_out_of_the_trace(self):
        for name, top, how in [("a tail call", TOP_KEEPS_TAIL, "at a tail call, "), ("a call", TOP_KEEPS_CALL, "at a call, ")]:
            bad = DEFS + helper(BUMP, "trace depends on x") + top
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    where, reason, hint = self.refusal(bad, arch, "passes")
                    self.assertEqual(where, "top")
                    self.assertIn(how + AT_CALL, reason)
                    self.assertIn("`bump`'s contract says `trace depends on x`", hint)
                    self.assertIn("this function's contract (`trace depends on n`) keeps out of it", hint)
                    self.assertNotIn("omits an argument", hint)
                    # the first way it gives: pass only what may show (here: the caller's contract lets the bytes show)
                    self.assertIn("Pass only what may show", hint)
                    widened = bad.replace("    trace depends on n\n", "    trace depends on buf, n\n")
                    self.assertNotEqual(widened, bad)
                    self.shown(widened, arch, "passes_widened")
                    # the second way: a helper without the jump, whose contract names nothing
                    self.assertIn("`select`", hint)
                    self.shown(DEFS + BUMP_NO_JUMP + top, arch, "passes_no_jump")

    def test_04_the_entry_keeps_the_general_hint(self):
        # the same body as `bump`, in a function nobody calls: its contract is the one asked for
        entry = DEFS + helper(BUMP, "").replace("bump", "top")
        for arch in ARCHES:
            with self.subTest(arch=arch):
                where, reason, hint = self.refusal(entry, arch, "entry")
                self.assertEqual(where, "top")
                self.assertIn(JUMP, reason)
                self.assertIn("contract `trace depends on` lists (none)", hint)
                self.assertNotIn("add `trace depends on", hint)
                self.assertNotIn("has no `trace depends on` clause", hint)

    def test_07_where_nothing_more_is_known_the_general_hint_is_given(self):
        general = "contract `trace depends on` lists"
        calling = {"in": {"x": "rdi"}, "out": "rax", "preserves": ["rbx"]}
        # no contract in hand
        self.assertIn(general + " (none)", ode_tool._diagnostic_hint("refused: " + JUMP, "x86_64"))
        # at a call of a function whose contract is not in hand, or names nothing (a pointer or the stack pointer
        # is what does not stay out of the trace then)
        for row, contracts in (({"asm": "call other"}, {}), ({"asm": "bl other"}, {"other": {"trace": [], "args": [("x", "number")]}}),
                               ({"asm": "add x0, x0, 1"}, {"other": {"trace": ["x"]}})):
            hint = ode_tool._diagnostic_hint("refused: at a call, " + AT_CALL, "arm64", contract={"trace": ["n"], "args": [("n", "number")]},
                                             row=row, contracts=contracts)
            self.assertIn(general + " n;", hint, row)
            self.assertNotIn("`other`", hint, row)
        # inside a helper that names every argument it has
        hint = ode_tool._diagnostic_hint("refused: " + JUMP, "x86_64", info={"name": "h"},
                                         contract={"trace": ["x"], "args": [("x", "number")], "calling": calling})
        self.assertIn(general + " x;", hint)
        # and the helper's hint, from the same call with the name left out of the contract
        hint = ode_tool._diagnostic_hint("refused: " + JUMP, "x86_64", info={"name": "h"},
                                         contract={"trace": [], "args": [("x", "number")], "calling": calling})
        self.assertIn("`fn h` has no `trace depends on` clause", hint)

    def test_05_the_programs_these_tests_start_from(self):
        # (If one of these fails, the tests above say nothing: each starts from a source that differs from one
        # of these in the clause alone.)
        for k, text in enumerate([DEFS + helper(BUMP, "trace depends on x") + TOP_SHOWS,
                                  DEFS + helper(FAR, "trace depends on p, d") + TOP_FAR,
                                  DEFS + helper(PICK, "trace depends on n, k") + TOP_PICK,
                                  DEFS + helper(LOW, "trace depends on t, n, k") + TOP_LOW]):
            for arch in ARCHES:
                with self.subTest(k, arch=arch):
                    self.shown(text, arch, f"start_{k}")


if __name__ == "__main__":
    unittest.main()
