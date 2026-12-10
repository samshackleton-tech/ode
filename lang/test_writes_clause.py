"""The `writes` clause of a loop: `writes out[.. j] = f(args)` (count up) and `writes out[j ..] = f(args)`
(count down).

What follows `=` names the whole list, by the use of a definition, as the contract's `ensures out = f(args)`
does; where the bytes are is said once, before `=`. There is one way to write it. (A slice of the list or a
place of it written after the closing parenthesis, `f(args)[.. j]`, `f(args)[j ..]`, `f(args)[i]`, was taken
and dropped, so that `f(args)[.. 999]` was taken too, and an index only under the name `i`; a use in
parentheses was taken as well.) What is tested, on x86-64 and AArch64:

- what is written after the use of a definition is found, whatever brackets the arguments have;
- a clause with anything there is refused by the compiler, with its line and the line to write; that line,
  put in its place, gives the source with the plain clause;
- a clause with no use of a definition after `=` (a list written out in place, a use in parentheses, a name)
  is refused by the compiler too, and what it says to write is what the contract has;
- the plain clause is `shown` by the verifier in Lean (`odeverify`) and the one in Rust (`ode-verify2`),
  whatever the loop's variables are called, and the place given out says it as written;
- the clause binds: a loop body or a bound that does not fit it is refused;
- the rule is the verifier's, not only the compiler's: the same body written by hand as instructions, with
  the place the compiler gives out, is shown, and with a list, a place of the list or a name after the `=` of
  its `wrote` line it is refused by the verifier for that, with a hint that can be followed;
- a definition that is not one list made from 0 on is refused by the verifier, and doing what the hint says
  gives a source that is shown;
- on Linux x86-64 the compiled code is run, and what it writes compared with bytes computed here.
"""
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
if os.path.join(ROOT, "proof-core") not in sys.path:
    sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import hl_ast
import ode_audit
import ode_tool
import ode_unified

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")
NOT_A_USE = "what a place says is written is said by the use of a definition"
NO_LIST = "a place says what is written by what is no list made thing by thing from 0 on"

HEAD = """\
def inc_bytes(src) {
    [ (src[j] + 1) % 256 for j in 0..64 ]
}

fn inc_copy(out: 64 bytes, src: n bytes, n: u64) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns 1
    trace depends on n
"""
UP = HEAD + """\
{
    for V in 0..64
        writes out[.. V] = RHS
    {
        let b := src[V]
        out[V] := (b + 1) & 255
    }
    return 1
}
"""
UNROLL = HEAD + """\
{
    unroll i in 0..1 {
        for g in 0..64
            writes out[.. g] = RHS
        {
            let b := src[g + i]
            out[g] := (b + 1) & 255
        }
    }
    return 1
}
"""
DOWN = HEAD + """\
{
    var j: u64 := 64
    while j > 0
        maintains j <= 64
        writes out[j ..] = RHS
        decreases j
    {
        j := j - 1
        let b := src[j]
        out[j] := (b + 1) & 255
    }
    return 1
}
"""


def up(var, rhs):
    return UP.replace("V", var).replace("RHS", rhs)


PLAIN = [
    ("the loop counts in i", up("i", "inc_bytes(src)")),
    ("the loop counts in g", up("g", "inc_bytes(src)")),
    ("inside `for i ... unroll`", UNROLL.replace("RHS", "inc_bytes(src)")),
    ("counting down", DOWN.replace("RHS", "inc_bytes(src)")),
]
# (name, the source with the plain clause, the same source with something after the use of the definition)
MORE = [
    ("a slice, the loop counts in i", up("i", "inc_bytes(src)"), up("i", "inc_bytes(src)[.. i]")),
    ("the place i, the loop counts in i", up("i", "inc_bytes(src)"), up("i", "inc_bytes(src)[i]")),
    ("a slice, the loop counts in g", up("g", "inc_bytes(src)"), up("g", "inc_bytes(src)[.. g]")),
    ("the place i, the loop counts in g", up("g", "inc_bytes(src)"), up("g", "inc_bytes(src)[i]")),
    ("the place g, the loop counts in g", up("g", "inc_bytes(src)"), up("g", "inc_bytes(src)[g]")),
    ("another place, the loop counts in g", up("g", "inc_bytes(src)"), up("g", "inc_bytes(src)[3 * g]")),
    ("a slice that is not the clause's", up("i", "inc_bytes(src)"), up("i", "inc_bytes(src)[.. 999]")),
    ("two places", up("i", "inc_bytes(src)"), up("i", "inc_bytes(src)[i][i]")),
    ("a sum", up("i", "inc_bytes(src)"), up("i", "inc_bytes(src) + 1")),
    ("a second list of arguments", up("i", "inc_bytes(src)"), up("i", "inc_bytes(src)(src)")),
    ("the place i, inside `for i ... unroll`", UNROLL.replace("RHS", "inc_bytes(src)"), UNROLL.replace("RHS", "inc_bytes(src)[i]")),
    ("a slice, inside `for i ... unroll`", UNROLL.replace("RHS", "inc_bytes(src)"), UNROLL.replace("RHS", "inc_bytes(src)[.. g]")),
    ("counting down, a slice", DOWN.replace("RHS", "inc_bytes(src)"), DOWN.replace("RHS", "inc_bytes(src)[j ..]")),
    ("counting down, the place i", DOWN.replace("RHS", "inc_bytes(src)"), DOWN.replace("RHS", "inc_bytes(src)[i]")),
]
WHOLE = "after `=` a `writes` clause names the whole list by the use of a definition"
NOTHING_AFTER = WHOLE + ", and nothing after it (where the bytes are is said once, before `=`): write `{line}`"
AS_THE_CONTRACT = (
    WHOLE
    + ", as the contract's `ensures out = f(args)` does "
    "(define `def f(args) {{ [ E for j in 0..N ] }}` for the whole result list, not a prefix slice or inline list): "
    "write `{line}`"
)


def lowered(text):
    parsed = ode_unified.parse_unified(text, src="<writes>", c_abi_fn="inc_copy")
    return {im["arch"]: tuple(im["lines"]) for f in parsed["fns"] for im in f["impls"].values()}


def refused(text, arch):
    """What the compiler says of the source for this machine: None where it lowers it."""
    try:
        ode_unified.target_source_view(ode_unified.parse_unified(text, src="<writes>", c_abi_fn="inc_copy"), arch, "<writes>")
    except ode_unified.UnifiedErr as exc:
        return str(exc)
    return None


def by_hand(text, change=lambda line: line):
    """The source with its body written by hand: the instructions and the places the compiler gives out for
    it, for each machine (`change` is put over each of their lines)."""
    parsed = ode_unified.parse_unified(text, src="<writes>", c_abi_fn="inc_copy")
    (fn,) = parsed["fns"]
    head = text[:text.index("{\n", text.index("fn inc_copy("))]
    (clauses,) = {tuple(im["extra_clauses"]) for im in fn["impls"].values()}
    bodies = [f"    for {arch} {{\n" + "".join(f"        {change(line)}\n" for line in im["lines"]) + "    }\n"
              for arch, im in sorted(fn["impls"].items())]
    return head + "".join(f"    {c}\n" for c in clauses) + "{\n" + "".join(bodies) + "}\n"


class WritesClauseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_writes_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, text, arch, tag):
        src = os.path.join(self.td, f"{tag}.ode")
        with open(src, "w") as f:
            f.write(text)
        obj = os.path.join(self.td, f"{tag}_{arch}.o")
        res = ode_audit.pack_verified(src, None, obj, os.path.join(self.td, f"{tag}_{arch}.proof"),
                                      fn_name="inc_copy", target=arch, c_abi=True, verifier="both")
        return obj, res

    def refusal(self, text, arch, tag):
        """(the verifier's reason, the diagnostic with its hint) of a source that is not shown."""
        with self.assertRaises(ode_audit.PackProofError, msg=tag) as ctx:
            self.pack(text, arch, tag)
        exc = ctx.exception
        by_sym = {exc.fn_sym: exc.info} if (exc.fn_sym and exc.info) else {}
        diag, _ = ode_tool.format_source_diagnostic(by_sym, exc.pc, exc.fn_sym, exc.reason, target=exc.target,
                                                    contract=exc.contract, spec_text=exc.spec_text)
        return str(exc.reason), diag

    def test_01_what_is_written_after_the_use_of_a_definition(self):
        for said, use, after in [
            ("f(src)", "f(src)", ""),
            ("f(src)[i]", "f(src)", "[i]"),
            ("f(src)[.. j]", "f(src)", "[.. j]"),
            ("f(src)[.. 3 * g]", "f(src)", "[.. 3 * g]"),
            ("f(src)[j ..]", "f(src)", "[j ..]"),
            ("f(src)[4 * g + 1 ..]", "f(src)", "[4 * g + 1 ..]"),
            ("m.f(src, n)[ i ]", "m.f(src, n)", "[ i ]"),
            ("f(a[0], b[i])[.. n[1]]", "f(a[0], b[i])", "[.. n[1]]"),    # brackets inside the slice and inside the arguments
            ("f(g(src), h(src[0]))[i]", "f(g(src), h(src[0]))", "[i]"),   # uses of definitions among the arguments
            ("f(src)[g]", "f(src)", "[g]"),                              # under any name
            ("f(src)[i][i]", "f(src)", "[i][i]"),                        # all of it
            ("f(src) + 1", "f(src)", "+ 1"),
            ("f(src)]", "f(src)", "]"),
            ("f(g[i])", "f(g[i])", ""),                                  # an index inside the arguments is no place of the list
            ("  f( src )  ", "f( src )", ""),
            # what does not begin with the use of a definition
            ("[ src[k] for k in 0..4 ]", None, ""),
            ("[i]", None, ""),
            ("src", None, ""),
            ("f(src", None, ""),
            ("(f(src))", None, ""),
            ("(f(src))[i]", None, ""),
            ("a.m.f(src)", None, ""),                                    # a definition of a file in use has one name before its own
            ("1f(src)", None, ""),
            ("", None, ""),
        ]:
            self.assertEqual(hl_ast.written_list(said), (use, after), said)

    def test_02_what_is_written_after_the_list_is_refused_with_the_line_to_write(self):
        for name, plain, other in MORE:
            self.assertNotEqual(plain, other, name)
            at = [k for k, (a, b) in enumerate(zip(plain.split("\n"), other.split("\n")), 1) if a != b]
            self.assertEqual(len(at), 1, name)
            want = plain.split("\n")[at[0] - 1].strip()
            self.assertRegex(want, r"^writes out\[(\.\. \w+|\w+ \.\.)\] = inc_bytes\(src\)$", name)
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    said = refused(other, arch)
                    self.assertEqual(said, f"<writes>: line {at[0]}: " + NOTHING_AFTER.format(line=want))
                    # the line it gives, put in the place of the clause, is the source with the plain clause
                    given = said.rsplit("write `", 1)[1][:-1]
                    lines = other.split("\n")
                    lines[at[0] - 1] = lines[at[0] - 1].replace(lines[at[0] - 1].strip(), given)
                    self.assertEqual("\n".join(lines), plain)
                    # ... which the compiler takes (test_03: and both verifiers show it)
                    self.assertIsNone(refused(plain, arch))
        # whatever the run of bytes is called
        self.assertEqual(refused(up("i", "inc_bytes(src)[i]").replace("out", "dst"), "x86_64"),
                         "<writes>: line 13: " + NOTHING_AFTER.format(line="writes dst[.. i] = inc_bytes(src)"))
        self.assertIsNone(refused(up("i", "inc_bytes(src)").replace("out", "dst"), "x86_64"))
        # the same is said to the one who packs the source
        name, plain, other = MORE[0]
        for arch in ARCHES:
            with self.assertRaises(ode_unified.UnifiedErr) as ctx:
                self.pack(other, arch, "more")
            self.assertEqual(str(ctx.exception), f"{os.path.join(self.td, 'more.ode')}: line 13: "
                             + NOTHING_AFTER.format(line="writes out[.. i] = inc_bytes(src)"))
            self.assertFalse(os.path.exists(os.path.join(self.td, f"more_{arch}.o")))

    def test_03_the_plain_forms_are_shown(self):
        for k, (name, text) in enumerate(PLAIN):
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    _, res = self.pack(text, arch, f"plain_{k}")
                    self.assertEqual(res["verdict"], "shown", f"{name} ({arch}): {res}")
                    for v in VERIFIERS:
                        self.assertTrue(res["verifiers"][v]["ok"], f"{name} ({arch}): {v}")

    def test_04_the_place_given_out_says_the_clause(self):
        for name, plain in PLAIN:
            for arch, lines in lowered(plain).items():
                wrote = [l.strip() for l in lines if l.strip().startswith("wrote ")]
                self.assertEqual(len(wrote), 1, f"{name} ({arch}): {wrote}")
                if "counting down" in name:
                    self.assertRegex(wrote[0], r"^wrote out\[[a-z0-9]+ \.\.\] = inc_bytes\(src\)$", f"{name} ({arch})")
                else:
                    self.assertRegex(wrote[0], r"^wrote out\[\.\. [a-z0-9]+\] = inc_bytes\(src\)$", f"{name} ({arch})")
        # where the clause ends: a brace, a comment or the next clause on its line changes nothing
        up_plain, down_plain = up("i", "inc_bytes(src)"), DOWN.replace("RHS", "inc_bytes(src)")
        for name, plain, text in [
            ("the brace on its line", up_plain, up_plain.replace("= inc_bytes(src)\n    {\n", "= inc_bytes(src) {\n")),
            ("a comment on its line", up_plain, up_plain.replace("= inc_bytes(src)\n    {\n", "= inc_bytes(src)  // not (src)[i]\n    {\n")),
            ("the loop's head on one line", up_plain, up_plain.replace("0..64\n        writes out[.. i] = inc_bytes(src)\n    {\n",
                                                                      "0..64 writes out[.. i] = inc_bytes(src) {\n")),
            ("the next clause on its line", down_plain, down_plain.replace("= inc_bytes(src)\n        decreases j\n", "= inc_bytes(src) decreases j\n")),
            ("the clause before another", down_plain, down_plain.replace("        maintains j <= 64\n        writes out[j ..] = inc_bytes(src)\n",
                                                                         "        writes out[j ..] = inc_bytes(src)\n        maintains j <= 64\n")),
            ("spaces in it", up_plain, up_plain.replace("writes out[.. i] = inc_bytes(src)", "writes out [ ..i ] = inc_bytes ( src )")),
        ]:
            self.assertNotEqual(text, plain, name)
            self.assertEqual(lowered(text), lowered(plain), name)

    def test_05_the_clause_binds(self):
        clause = "writes out[.. i] = inc_bytes(src)"
        good = up("i", "inc_bytes(src)")
        self.assertIn(clause, good)
        other_list = good.replace("def inc_bytes(src) {", "def dec_bytes(src) {\n    [ (src[j] + 255) % 256 for j in 0..64 ]\n}\n\ndef inc_bytes(src) {")
        for name, text, why in [
            # the body writes another byte than the list has: a run of the code shows it
            ("wrong body", good.replace("(b + 1) & 255", "(b + 2) & 255"), "concrete execution disagrees with contract"),
            # the clause says one byte more than is written
            ("one byte more", good.replace(clause, "writes out[.. i + 1] = inc_bytes(src)"), "a byte of the run is not known written"),
            # the clause names another list than the contract
            ("another list", other_list.replace(clause, "writes out[.. i] = dec_bytes(src)"), "need entail"),
            # no clause: what is written is not known at the end
            ("no clause", good.replace("        " + clause + "\n", ""), "a byte of the run is not known written"),
        ]:
            self.assertNotEqual(text, good, name)
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    reason, _ = self.refusal(text, arch, "binds")
                    self.assertIn(why, reason)

    def test_06_what_is_no_use_of_a_definition_is_refused_and_what_is_said_can_be_done(self):
        for var, rhs in [("i", "[ (src[j] + 1) % 256 for j in 0..64 ]"), ("g", "(inc_bytes(src))"), ("g", "(inc_bytes(src))[g]"),
                         ("g", "src"), ("i", "64")]:
            bad = up(var, rhs)
            at = [n for n, line in enumerate(bad.split("\n"), 1) if line.strip().startswith("writes ")]
            self.assertEqual(len(at), 1, rhs)
            for arch in ARCHES:
                with self.subTest(rhs, arch=arch):
                    self.assertEqual(refused(bad, arch),
                                     f"<writes>: line {at[0]}: " + AS_THE_CONTRACT.format(line=f"writes out[.. {var}] = f(args)"))
            # doing what it says: after `=`, what the contract's `ensures out = ...` has after its `=`
            ensured = [l.split("=", 1)[1].strip() for l in bad.splitlines() if l.strip().startswith("ensures out =")]
            self.assertEqual(ensured, ["inc_bytes(src)"])
            fixed = bad.replace(f"writes out[.. {var}] = {rhs}", f"writes out[.. {var}] = {ensured[0]}")
            self.assertEqual(fixed, up(var, "inc_bytes(src)"))                    # (test_03: shown)
        # counting down, the line to write counts down; and the run of bytes is called as the source calls it
        self.assertEqual(refused(DOWN.replace("RHS", "src"), "arm64"),
                         "<writes>: line 15: " + AS_THE_CONTRACT.format(line="writes out[j ..] = f(args)"))
        self.assertEqual(refused(up("i", "src").replace("out", "dst"), "arm64"),
                         "<writes>: line 13: " + AS_THE_CONTRACT.replace("ensures out", "ensures dst").format(line="writes dst[.. i] = f(args)"))

    def test_08_a_definition_that_is_no_list_from_0_on_is_refused_for_that_and_the_hint_can_be_followed(self):
        one_list = "def inc_bytes(src) {\n    [ (src[j] + 1) % 256 for j in 0..64 ]\n}\n"
        self.assertTrue(up("i", "inc_bytes(src)").startswith(one_list))
        # A forwarding definition reaching an `(each ... 0 hi)` definition IS now shown by both verifiers.
        fwd_defs = "def inc2(src) {\n    [ (src[j] + 1) % 256 for j in 0..64 ]\n}\ndef inc_bytes(src) { inc2(src) }\n"
        fwd_src = up("i", "inc_bytes(src)").replace(one_list, fwd_defs)
        for arch in ARCHES:
            with self.subTest("forwarding def shown", arch=arch):
                _, res = self.pack(fwd_src, arch, "fwd_list")
                self.assertEqual(res["verdict"], "shown", f"fwd ({arch}): {res}")
                for v in VERIFIERS:
                    self.assertTrue(res["verifiers"][v]["ok"], f"fwd ({arch}): {v}")
        for name, defs in [
            ("calls a scalar def", "def scal(src) { src[0] + 1 }\ndef inc_bytes(src) { scal(src) }\n"),
            ("a let before the list", "def inc_bytes(src) {\n    let k = 1\n    [ (src[j] + k) % 256 for j in 0..64 ]\n}\n"),
            ("a named bound", "const N64 = 64\ndef inc_bytes(src) {\n    [ (src[j] + 1) % 256 for j in 0..N64 ]\n}\n"),
        ]:
            bad = up("i", "inc_bytes(src)").replace(one_list, defs)
            self.assertIn(defs, bad)
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    reason, diag = self.refusal(bad, arch, "no_list")
                    self.assertIn(NO_LIST, reason)
                    hint = [l.strip() for l in diag.splitlines() if l.strip().startswith("hint:")]
                    self.assertEqual(len(hint), 1, diag)
                    self.assertIn("`def f(args) { [ E for j in 0..N ] }` with a number for N", hint[0])
                    # doing what it says: the definition written as one list from 0 on, with a number for its bound
                    _, res = self.pack(bad.replace(defs, one_list), arch, "one_list")
                    self.assertEqual(res["verdict"], "shown", f"{name} ({arch}): {res}")

    def test_09_the_rule_is_the_verifiers_too_a_place_written_by_hand(self):
        comprehension = "[ (src[j] + 1) % 256 for j in 0..64 ]"
        for way, plain, where in [("up", up("i", "inc_bytes(src)"), ", up to a place"),
                                  ("down", DOWN.replace("RHS", "inc_bytes(src)"), ", from a place on")]:
            hand = by_hand(plain)
            self.assertEqual(hand.count("= inc_bytes(src)\n"), 3, hand)          # the contract's, and a place for each machine
            self.assertEqual(hand.count("        wrote out["), 2, hand)
            self.assertNotIn("writes out[", hand)
            for arch in ARCHES:
                # as the compiler gives it out, it is shown: what follows is refused for the `wrote` line alone
                _, res = self.pack(hand, arch, f"hand_{way}")
                self.assertEqual(res["verdict"], "shown", f"{way} ({arch}): {res}")
                for v in VERIFIERS:
                    self.assertTrue(res["verifiers"][v]["ok"], f"{way} ({arch}): {v}")
            for k, rhs in enumerate([comprehension, "inc_bytes(src)[REG]", "src"]):
                def other(line):
                    if not line.strip().startswith("wrote "):
                        return line
                    reg = re.search(r"out\[(?:\.\. )?(\w+)", line).group(1)
                    return line.replace("= inc_bytes(src)", "= " + rhs.replace("REG", reg))
                bad = by_hand(plain, other)
                self.assertEqual(len([1 for a, b in zip(hand.split("\n"), bad.split("\n")) if a != b]), 2, rhs)
                for arch in ARCHES:
                    with self.subTest(way, rhs=rhs, arch=arch):
                        reason, diag = self.refusal(bad, arch, f"hand_{way}_{k}")
                        self.assertIn(NOT_A_USE + where, reason)
                        hint = [l.strip() for l in diag.splitlines() if l.strip().startswith("hint:")]
                        self.assertEqual(len(hint), 1, diag)
                        # the hint says what to write in a place, and names nothing that is refused
                        self.assertIn("`wrote out[.. R] = f(args)`", hint[0])
                        self.assertIn("`wrote out[R ..] = f(args)`", hint[0])
                        self.assertIn("`ensures out = f(args)`", hint[0])
                        self.assertNotIn("writes", hint[0])
                        self.assertNotIn("for j in", hint[0])
                # doing what it says: after `=`, what the contract's `ensures out = ...` has after its `=`
                ensured = [l.split("=", 1)[1].strip() for l in bad.splitlines() if l.strip().startswith("ensures out =")]
                self.assertEqual(ensured, ["inc_bytes(src)"])
                fixed = "\n".join(l.split("=", 1)[0] + "= " + ensured[0] if l.strip().startswith("wrote ") else l for l in bad.split("\n"))
                self.assertEqual(fixed, hand)
        # a body in the high-level language never comes to that refusal, and would be given no hint for it
        self.assertIn(NOT_A_USE, reason)
        self.assertIn("`wrote out[.. R] = f(args)`", ode_tool._diagnostic_hint(reason, "x86_64"))
        self.assertIsNone(ode_tool._diagnostic_hint(reason, "x86_64", info={"hl_meta": True}))

    def test_10_the_documents_teach_the_one_way(self):
        seen = 0
        for name in ("docs/QUICKSTART.md", "paper/quickstart.typ"):
            with open(os.path.join(ROOT, name), encoding="utf-8") as f:
                text = f.read()
            for said in re.findall(r"`writes \w+\[[^\]`]*\] = ([^`]*)`", text):
                self.assertEqual(hl_ast.written_list(said), (said, ""), f"{name}: {said}")
                seen += 1
        self.assertGreaterEqual(seen, 2)
        # Authoritative grammar in paper/ode.typ Appendix B has `qident '(' sexpr_list? ')'` after `=`, never general `sexpr`.
        with open(os.path.join(ROOT, "paper", "ode.typ"), encoding="utf-8") as f:
            ode_typ = f.read()
        self.assertIn("'writes' IDENT '[' ('..' sexpr | sexpr '..') ']' '=' qident '(' sexpr_list? ')'", ode_typ)

    @unittest.skipUnless(IS_LINUX_X86 and (shutil.which("cc") or shutil.which("gcc")), "runs the x86-64 code on Linux x86-64")
    def test_07_native_bytes_match_bytes_computed_here(self):
        progs = {"up": up("i", "inc_bytes(src)"), "unroll": UNROLL.replace("RHS", "inc_bytes(src)"), "down": DOWN.replace("RHS", "inc_bytes(src)")}
        rng = random.Random(20261129)
        inputs = [[0] * 64, [255] * 64, [254] * 64, [rng.randrange(256) for _ in range(64)], [rng.randrange(256) for _ in range(64)]]
        ran = 0
        for name, text in progs.items():
            obj, res = self.pack(text, "x86_64", f"native_{name}")
            self.assertEqual(res["verdict"], "shown", name)
            arrays, checks = [], []
            for k, data in enumerate(inputs):
                want = [(v + 1) % 256 for v in data]
                arrays.append(f"static const uint8_t s{k}[64] = {{{', '.join(map(str, data))}}};")
                arrays.append(f"static const uint8_t w{k}[64] = {{{', '.join(map(str, want))}}};")
                checks.append(f"memset(out, 0xA5, sizeof out); CHK({res['symbol']}(out + 8, s{k}, 64ULL) == 1ULL);")
                checks.append(f"CHK(memcmp(out + 8, w{k}, 64) == 0);")
                checks.append("for (int i = 0; i < 8; i++) { CHK(out[i] == 0xA5); CHK(out[72 + i] == 0xA5); }")   # nothing beside the 64 bytes
            c_src = "\n".join([
                "#include <stdint.h>", "#include <stdio.h>", "#include <string.h>",
                f"uint64_t {res['symbol']}(uint8_t *, const uint8_t *, uint64_t);",
                '#define CHK(c) do { if (!(c)) { fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; } } while (0)',
                *arrays, "int main(void) {", "    uint8_t out[80];", *("    " + c for c in checks),
                f'    printf("writes_native: OK %d\\n", {len(checks)});', "    return 0;", "}", ""])
            c_path, exe = os.path.join(self.td, f"run_{name}.c"), os.path.join(self.td, f"run_{name}")
            with open(c_path, "w") as f:
                f.write(c_src)
            subprocess.run([shutil.which("cc") or shutil.which("gcc"), "-O1", "-o", exe, c_path, obj], check=True, capture_output=True, text=True)
            r = subprocess.run([exe], capture_output=True, text=True)
            self.assertEqual((r.returncode, r.stdout.strip()), (0, f"writes_native: OK {len(checks)}"), f"{name}: {r.stderr}")
            ran += 1
        self.assertEqual(ran, 3)


if __name__ == "__main__":
    unittest.main()
