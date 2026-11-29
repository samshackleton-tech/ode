"""A body is all statements of the high-level language or all instructions; one that has both says so.

In the last suite one model wrote, in seven rounds of one task: instructions with variables for operands
in a high-level body (`sha256h abcd, efgh, lo`, `.sha256h abcd efgh lo`, `sha256h qabcd, qefgh, vlo.4s`),
which got "expected assignment or call statement"; and a high-level `for ... unroll` around instructions,
which got "assembly body ends with `}` instead of `ret`" and "`for pair in 0..2 unroll {`: instruction
not in x86.tab". What is tested:

- test_01: an instruction in a high-level body is refused as that, at its line; for the four that have
  a statement form the refusal gives the statement, with the writer's own names where they are names;
  the statement put in place of the instruction is `shown`;
- test_02: a body that reads as instructions and has a high-level statement is refused with both
  lines named (the model's two shapes on x86-64, and a `let` beside a `mov`); what the refusal says to
  do is `shown` both ways: the instruction's effect as a statement, and the whole body as instructions;
- test_03: bodies that are all the one or all the other are read as before: a block of instructions
  with names for registers, an assignment (`res := 0`) and a use of an `inline fn`; a high-level body
  whose variables have the names of instructions;
- test_04: which lines read as instructions: the mnemonics of both tables, the dotted form, `ret`
  alone; not a statement that assigns, not a call, not a word of no table;
- test_05: no block of instructions of any `.ode` source of the repository is taken for one that has
  both (an assignment such as `idx := 0` is of a block of instructions too).
"""
import os
import re
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)

import hl_ast
import ode_audit
import ode_unified
import test_sha256_hl as sha

TASKS = sha.TASKS
VERIFIERS = ("odeverify", "verify2")
BOTH = "a body is all statements of the high-level language or all instructions"

SCALAR = """\
fn f(a: u64, b: u64) -> u64
    requires a <= 100, b <= 100
    returns a + b + 1
    trace depends on a, b
"""
# a `let` beside an instruction, in a body for both machines
LET_AND_ADD = SCALAR + """\
{
    var s: u64 := a + b
    add s, s, 1
    return s
}
"""
AS_STATEMENTS = LET_AND_ADD.replace("    add s, s, 1\n", "    s := s + 1\n")
AS_INSTRUCTIONS = SCALAR + """\
    stack 0
{
    for arm64 {
        add x0, x0, x1
        add x0, x0, 1
        ret
    }
    for x86_64 {
        mov rax, rdi
        add rax, rsi
        add rax, 1
        ret
    }
}
"""
# the model's shape on x86-64: a high-level loop around instructions
UNROLL_AROUND = SCALAR + """\
    stack 0
{
    for x86_64 {
        mov rax, rdi
        for r in 0..1 unroll {
            add rax, rsi
        }
        add rax, 1
        ret
    }
    for arm64 {
        add x0, x0, x1
        add x0, x0, 1
        ret
    }
}
"""
# all instructions, with what a block of instructions may hold besides them
ALL_INSTRUCTIONS = """\
inline fn bump for x86_64 (r: gpr) changes r {
    add r, 1
}
inline fn bump for arm64 (r: gpr) changes r {
    add r, r, 1
}
""" + SCALAR + """\
    stack 0
{
    for x86_64 {
        reg res = rax
        res := 0
        add res, rdi
        add res, rsi
        bump(res)
        ret
    }
    for arm64 {
        reg res = x0, other = x1
        add res, res, other
        bump(res)
        ret
    }
}
"""
# all statements, the variables named as instructions are
ALL_STATEMENTS = SCALAR + """\
{
    var add: u64 := a
    let mov: u64 := b
    add := add + mov
    add += 1
    return add
}
"""


# an `inline fn` whose first line is an instruction (the model's second helper)
STEP_FIRST = sha.NEXT4_DEF + """\
inline fn step(var w0: u32x4, w1: u32x4, w2: u32x4, w3: u32x4) {
    FIRST
    w0 := sha256su1(w0, w2, w3)
}
""" + sha.NEXT4_HEAD + """\
for arm64 {
    var w0: u32x4 := m.u32x4(0)
    let w1: u32x4 := m.u32x4(16)
    let w2: u32x4 := m.u32x4(32)
    let w3: u32x4 := m.u32x4(48)
    step(w0, w1, w2, w3)
    out.u32x4(0) := w0
}
"""


def blocks_of(text):
    """The lines of every `for <machine> ... { ... }` block of a source (to its matching brace)."""
    out = []
    for m in re.finditer(r"(?m)^[^/\n]*\bfor[ \t]+(?:x86_64|arm64)\b[^{]*\{", text):
        depth, k = 1, m.end()
        while depth and k < len(text):
            depth += {"{": 1, "}": -1}.get(text[k], 0)
            k += 1
        out.append(text[m.end():k - 1].splitlines())
    return out


def lowered(src_text):
    parsed = ode_unified.parse_unified(src_text, src="<mixed>", c_abi_fn="f", stores=(TASKS,))
    im = [fn for fn in parsed["fns"] if fn["name"] == "f"][0]["impls"]
    return {arch: (tuple(v["lines"]), v.get("hl_err")) for arch, v in im.items()}


class MixedBodyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_mixed_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def refusal(self, src_text):
        """What the compiler says of a source it does not lower (one text, whatever the machines)."""
        try:
            got = lowered(src_text)
        except ode_unified.UnifiedErr as e:
            return str(e)
        errs = {e for _, e in got.values()}
        self.assertEqual(len(errs), 1, got)
        self.assertNotIn(None, errs, src_text)
        return errs.pop()

    def assert_shown(self, src_text, tag, arches=("x86_64", "arm64")):
        for arch in arches:
            src = os.path.join(self.td, f"{tag}.ode")
            with open(src, "w") as f:
                f.write(src_text)
            res = ode_audit.pack_verified(src, None, os.path.join(self.td, f"{tag}_{arch}.o"), os.path.join(self.td, f"{tag}_{arch}.proof"),
                                          fn_name="f", target=arch, c_abi=True, verifier="both", stores=(TASKS,))
            self.assertEqual(res["verdict"], "shown", f"{tag} ({arch}): {res}")
            for v in VERIFIERS:
                self.assertTrue(res["verifiers"][v]["ok"], f"{tag} ({arch}): {v}")

    def test_01_an_instruction_in_a_high_level_body(self):
        h = "    abcd := sha256h(abcd, efgh, wk)\n"
        h2 = "    efgh := sha256h2(efgh, old, wk)\n"
        su0 = "    w0 := sha256su0(w0, w1)\n"
        su1 = "    w0 := sha256su1(w0, w2, w3)\n"
        for good, st in ((sha.ROUNDS4, h), (sha.ROUNDS4, h2), (sha.NEXT4, su0), (sha.NEXT4, su1)):
            self.assertEqual(good.count(st), 1)
        # (the instruction as the model wrote it, the statement it stands for, the source, its line, the statement the refusal gives)
        cases = (
            ("sha256h abcd, efgh, wk", h, sha.ROUNDS4, 15, "abcd := sha256h(abcd, efgh, wk)"),
            (".sha256h abcd, efgh, wk", h, sha.ROUNDS4, 15, "abcd := sha256h(abcd, efgh, wk)"),
            (".sha256h abcd efgh wk", h, sha.ROUNDS4, 15, "abcd := sha256h(abcd, efgh, wk)"),
            ("sha256h2 efgh, old, wk", h2, sha.ROUNDS4, 16, "efgh := sha256h2(efgh, old, wk)"),
            ("sha256su0 w0, w1", su0, sha.NEXT4, 18, "w0 := sha256su0(w0, w1)"),
            ("sha256su1 w0, w2, w3", su1, sha.NEXT4, 19, "w0 := sha256su1(w0, w2, w3)"),
            # operands that are no names of variables: the form, with names of its own
            ("sha256h qabcd, qefgh, vwk.4s", h, sha.ROUNDS4, 15, "x := sha256h(x, y, wk)"),
            ("sha256h q0, q1, v2.4s", h, sha.ROUNDS4, 15, "x := sha256h(x, y, wk)"),
            ("sha256su1 v0.4s, v2.4s, v3.4s", su1, sha.NEXT4, 19, "x := sha256su1(x, y, z)"),
            ("sha256h abcd, efgh", h, sha.ROUNDS4, 15, "x := sha256h(x, y, wk)"),          # two names where it takes three
            ("sha256su0 w0, w1, w2", su0, sha.NEXT4, 18, "x := sha256su0(x, y)"),          # three where it takes two
        )
        followed = 0
        for written, st, good, line, statement in cases:
            with self.subTest(written):
                name = written.lstrip(".").split()[0]
                err = self.refusal(good.replace(st, "    " + written + "\n"))
                self.assertTrue(err.endswith(
                    f"line {line}: `{written}` is an instruction, in a body of the high-level language: {BOTH}; "
                    f"as a statement, `{name}` is written `{statement}`"), err)
                given = re.findall(r"is written `([^`]+)`$", err)
                self.assertEqual(given, [statement])
                if given[0] == st.strip():                                  # the statement the refusal gives, put in its place
                    self.assertEqual(good.replace(st, "    " + written + "\n").replace("    " + written + "\n", "    " + given[0] + "\n"), good)
                    followed += 1
        self.assertEqual(followed, 6)
        for tag, good in (("rounds4", sha.ROUNDS4), ("next4", sha.NEXT4)):
            self.assert_shown(good, "followed_" + tag, arches=("arm64",))
        # an instruction with no statement form: refused as an instruction all the same, with no statement given
        err = self.refusal(sha.NEXT4.replace(su0, "    fmov d0, x1\n"))
        self.assertTrue(err.endswith(f"line 18: `fmov d0, x1` is an instruction, in a body of the high-level language: {BOTH}"), err)
        # in an `inline fn` that takes its parameters as the high-level language does (the model's first round)
        inline = sha.COMPRESS.replace("    abcd := sha256h(abcd, efgh, wk)\n", "    sha256h abcd, efgh, wk\n")
        self.assertNotEqual(inline, sha.COMPRESS)
        err = self.refusal(inline)
        self.assertTrue(err.endswith(f"line 4: `sha256h abcd, efgh, wk` is an instruction, in a body of the high-level language: {BOTH}; "
                                     f"as a statement, `sha256h` is written `abcd := sha256h(abcd, efgh, wk)`"), err)

        # the dotted form as the first line of a body (nothing before it to be read with)
        for first in (".sha256su0 w0, w1", "sha256su0 w0, w1"):
            with self.subTest(first=first):
                err = self.refusal(STEP_FIRST.replace("FIRST", first))
                self.assertTrue(err.endswith(f"line 11: `{first}` is an instruction, in a body of the high-level language: {BOTH}; "
                                             f"as a statement, `sha256su0` is written `w0 := sha256su0(w0, w1)`"), err)
        self.assert_shown(STEP_FIRST.replace("FIRST", "w0 := sha256su0(w0, w1)"), "step_first", arches=("arm64",))
        # a label there: no instruction, and no line of a high-level body either
        err = self.refusal(STEP_FIRST.replace("FIRST", "@again:"))
        self.assertTrue(err.endswith(f"line 11: `@again:` is a line of a block of instructions, in a body of the high-level language: {BOTH}"), err)
        # an instruction with a character no statement has (the address of `data`)
        err = self.refusal(STEP_FIRST.replace("FIRST", "vmovaps xmm0, xmmword ptr [rip + #k]"))
        self.assertTrue(err.endswith(f"line 11: `vmovaps xmm0, xmmword ptr [rip + #k]` is an instruction, in a body of the high-level language: {BOTH}"), err)
        err = self.refusal(STEP_FIRST.replace("FIRST", "w0 := w0 $ w1"))
        self.assertTrue(err.endswith("line 11: unexpected character '$'"), err)
        # a line that is neither kind: said as before
        err = self.refusal(sha.NEXT4.replace(su0, "    frobnicate w0, w1\n"))
        self.assertTrue(err.endswith("line 18: expected assignment or call statement"), err)
        err = self.refusal(STEP_FIRST.replace("FIRST", "% w0"))
        self.assertTrue(err.endswith("line 11: unexpected token '%' at start of statement"), err)

    def test_02_a_high_level_statement_in_a_body_of_instructions(self):
        err = self.refusal(LET_AND_ADD)
        self.assertTrue(err.endswith(
            f"line 6: `var s: u64 := a + b` is a statement of the high-level language, and line 7 (`add s, s, 1`) is an instruction: {BOTH}"), err)
        # what it says to do, both ways
        self.assert_shown(AS_STATEMENTS, "as_statements")
        self.assert_shown(AS_INSTRUCTIONS, "as_instructions")
        # the model's shape: a high-level loop around instructions, in a block for one machine
        err = self.refusal(UNROLL_AROUND)
        self.assertTrue(err.endswith(
            f"line 9: `for r in 0..1 unroll {{` is a statement of the high-level language, and line 8 (`mov rax, rdi`) is an instruction: {BOTH}"), err)
        self.assert_shown(UNROLL_AROUND.replace("        for r in 0..1 unroll {\n            add rax, rsi\n        }\n", "        add rax, rsi\n"), "loop_written_out")
        # the Quickstart says so where it names blocks of instructions
        with open(os.path.join(ROOT, "docs", "QUICKSTART.md"), encoding="utf-8") as f:
            self.assertIn("block may hold raw `x86.tab`/`arm64.tab` instructions instead (never both kinds)", f.read())
        # a label among statements
        err = self.refusal(sha.NEXT4.replace("    w0 := sha256su0(w0, w1)\n", "    @again:\n"))
        self.assertTrue(err.endswith(
            f"line 14: `var w0: u32x4 := m.u32x4(0)` is a statement of the high-level language, "
            f"and line 18 (`@again:`) is a line of a block of instructions: {BOTH}"), err)

    def test_03_bodies_of_one_kind_are_read_as_before(self):
        got = lowered(ALL_INSTRUCTIONS)
        self.assertEqual({a: e for a, (_, e) in got.items()}, {"x86_64": None, "arm64": None})
        self.assert_shown(ALL_INSTRUCTIONS, "all_instructions")
        got = lowered(ALL_STATEMENTS)
        self.assertEqual({a: e for a, (_, e) in got.items()}, {"x86_64": None, "arm64": None})
        self.assertIn("add", " ".join(got["arm64"][0]))
        self.assert_shown(ALL_STATEMENTS, "all_statements")
    def test_05_no_block_of_the_repository_is_taken_for_one_that_has_both(self):
        files = as_instructions = 0
        for top in ("std", "paper", "proof-core", "lang"):
            for folder, _, names in os.walk(os.path.join(ROOT, top)):
                if ".lake" in folder or os.sep + "target" in folder:
                    continue
                for name in sorted(n for n in names if n.endswith(".ode")):
                    with open(os.path.join(folder, name), encoding="utf-8") as f:
                        text = f.read()
                    files += 1
                    for body in blocks_of(text):
                        if not hl_ast.is_hl_body(body):
                            as_instructions += 1
                            self.assertIsNone(hl_ast.mixed_body(body), f"{os.path.join(folder, name)}: {hl_ast.mixed_body(body)}")
        self.assertGreater(files, 200)
        self.assertGreater(as_instructions, 50)

    def test_04_which_lines_read_as_instructions(self):
        yes = {"mov rax, rdi": "mov", "add x0, x0, 1": "add", "sha256h q0, q1, v2.4s": "sha256h", ".sha256h X Y Z": "sha256h",
               "vpaddd xmm0, xmm15, xmm5": "vpaddd", "ldr q0, [x1, 0]": "ldr", "ret": "ret", "sha256su0 w0, w1": "sha256su0",
               "b somewhere": "b", "jmp somewhere": "jmp"}
        for line, word in yes.items():
            self.assertEqual(hl_ast.instruction_word(line), word, line)
        for line in ("add := add + mov", "add += 1", "x := sha256h(x, y, wk)", "sha256h(x, y, wk)", "frobnicate a, b", "let mov: u64 := b",
                     "return add", "bump(rax)", "foo bar", "", "}", "add", "if eq {", "@again:", "s + 1"):
            self.assertIsNone(hl_ast.instruction_word(line), line)
        yes_alone = {"ret": "ret", "vzeroupper": "vzeroupper", "call somewhere": "call", "bl somewhere": "bl", "b.eq somewhere": "b", "b.hs @again": "b"}
        for line, word in yes_alone.items():
            self.assertEqual(hl_ast.instruction_word(line), word, line)
        for line in ("call", "bl", "b", "jmp", "mov", "b.eq", "x.eq somewhere", "out.u32x4(0) := v", "v.u32(4)"):   # these take an operand; these are none
            self.assertIsNone(hl_ast.instruction_word(line), line)
        self.assertEqual({l: hl_ast.asm_line(l) for l in ("mov x9, x1", "ret", "@again:", "reg t = rax", "frame {", "place {", "let t := 1", "if eq {", "bump(rax)", "")},
                         {"mov x9, x1": "an instruction", "ret": "an instruction", "@again:": "a line of a block of instructions",
                          "reg t = rax": "a line of a block of instructions", "frame {": "a line of a block of instructions",
                          "place {": None, "let t := 1": None, "if eq {": None, "bump(rax)": None, "": None})
        # the four the tables give no written form are rows of the tables all the same
        import odec
        rows = {t: (odec._asm_mod(t).ROWS if t == "arm64" else [v[0] for v in odec._asm_mod(t).ROWS.values()]) for t in ("x86_64", "arm64")}
        no_form = {t: {r.name for r in rows[t] if r.asm == "-"} for t in rows}
        self.assertTrue({"call", "ret"} <= no_form["x86_64"] and {"bl", "b", "ret"} <= no_form["arm64"], no_form)
        self.assertEqual(set(hl_ast._CONTROL_WITH_OPERAND + hl_ast._CONTROL_ALONE), {"call", "bl", "b", "ret"})
        # a body that has both: the first line of each kind; a comment counts for nothing
        body = ["let s := a + b", "", "    // mov x9, x1 in a comment", "mov x9, x1", "return s"]
        self.assertEqual(hl_ast.mixed_body(body), ((0, "let s := a + b"), (3, "mov x9, x1")))
        self.assertIsNone(hl_ast.mixed_body(body[:3] + body[4:]))
        self.assertIsNone(hl_ast.mixed_body(["mov rax, rdi", "add rax, 1", "ret"]))
        self.assertEqual(hl_ast.mixed_body(["mov x9, x1 // s := 1", "return s"]), ((1, "return s"), (0, "mov x9, x1")))
        self.assertIsNone(hl_ast.mixed_body(["reg s = rax", "s := 1", "add s, rdi", "ret"]))     # `:=` is of a block of instructions too
        self.assertEqual(hl_ast.mixed_body(["mov x9, x1", "while s < 3 {"]), ((1, "while s < 3 {"), (0, "mov x9, x1")))
        for src in (sha.ROUNDS4, sha.NEXT4, sha.COMPRESS, sha.ROUNDS4_BY_HAND, sha.NEXT4_BY_HAND, sha.SU0_X86_BY_HAND,
                    AS_STATEMENTS, AS_INSTRUCTIONS, ALL_INSTRUCTIONS, ALL_STATEMENTS):
            self.assertIsNone(hl_ast.mixed_body(src[src.index("fn f("):].splitlines()), src)


if __name__ == "__main__":
    unittest.main()
