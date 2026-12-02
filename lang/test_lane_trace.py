"""A counterexample to code that moves words through vector registers says where each word went.

When code is run and its result is not the contract's, the refusal gives the input, what was wanted and
what was got. For a kernel of many hundred instructions that leaves one question open: is the layout
wrong (a word loaded, shuffled or transposed to the wrong place) or the arithmetic? In the last suite
every one of the 25 such refusals of vector code read "all N words differ", and the trace that answers
the question could be had only from `ode advise --lanes`, which the one who wrote the code could not run.

The trace is of one run of the function on arguments whose every 32-bit word is a number that names it
(`a[3]`). It gave a line for an instruction only where the instruction's text held one of a list of
names, and the list had `ext.16b`, which no instruction's text holds: AArch64's `ext` was never traced,
nor a register copied to another, nor `ld1`; `rev32` and `sha256su0` were, though they compute. The rule
is now of one sentence and holds no name: a line for each instruction, of the function or of one it
calls, that leaves a word of an argument in a vector register it wrote. What is tested, on x86-64 and
AArch64:

- test_01: each row of the two tables whose meaning is a list of lanes (`X = lanes(Y.1, Y.2, Y.3, Z.0)`),
  run alone on named words, gives the line the table's own list gives; so do a copy, a load of another
  form, and the shuffles and blends the Quickstart gives the lanes of; a row that computes gives none;
- test_02: a function `shown` to write the layout a `def` gives is traced as moving just those words;
- test_03: code that disagrees with its contract is refused with the counterexample and, after it, the
  trace: in the error, and in what `ode pack` prints;
- test_04: the trace is of the run the counterexample was found on: its numbers are the probe's;
- test_05: `ode advise --lanes` gives the same lines, and looks for a counterexample as far as `ode pack`;
- test_06: no trace where no vector register gets a word of an argument (code without vectors; vectors
  that only compute), and none for code that is `shown`;
- test_07: an instruction of a function that is called is traced, with its own line;
- test_08: bounds: 48 lines are given in full, at 49 the trace says how many there were; a run that
  stops early says why;
- test_09: random programs of the lane-moving rows against a model that reads the table's lists;
- test_10: the words of every kind of argument are named: a run of bytes, eight or sixteen words, a
  word and a counter passed in a register; a lane that is no word of an argument is given in hex;
- test_11: for a function with a calling convention of its own, `ode advise --lanes` passes the
  arguments in the registers the function says (it passed them in the C ABI's, and so called code
  `shown` by both verifiers FALSE);
- test_12: so too for a function of more parameters than the C ABI has registers for, which another
  function of the source calls;
- test_13: where no run can be made (a kind of argument the probes cannot make up; an argument with no
  register), `ode advise --lanes` says that and does not say that no instruction moves a word.
"""
import contextlib
import io
import os
import random
import re
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "advice")):
    if d not in sys.path:
        sys.path.insert(0, d)

import estimate
import ode_audit
import ode_tool
import ode_unified
import refute_conc

ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")
TABLES = {"x86_64": os.path.join(ROOT, "core", "x86.tab"), "arm64": os.path.join(ROOT, "arm64", "arm64.tab")}
HEADING = "SIMD lane trace (%s, %s): the words of the arguments as each instruction leaves them in a vector register (`x[3]` is 32-bit word 3 of the argument `x`)"
EVENT = re.compile(r"^  line +(\d+) \| (.*?) +-> (\w+) = \[(.*)\]$")

# an instruction block: two arguments loaded into registers 0 and 1, one instruction, the result stored
BLOCK = {
    "x86_64": ("for x86_64 needs avx {", ("vmovdqu xmm0, [rsi]", "vmovdqu xmm1, [rdx]"), "vmovdqu [rdi], xmm2", "xmm"),
    "arm64": ("for arm64 {", ("ldr q0, [x1]", "ldr q1, [x2]"), "str q2, [x0]", "v"),
}
ONE_INSTRUCTION = """\
fn f(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = a
    stack 0
HEAD
    LOAD0
    LOAD1
    INSTRUCTION
    STORE
    ret
}
"""

# what the Quickstart says of each: `ext4 = [a1,a2,a3,b0]`, `unpacklo32 = [a0,b0,a1,b1]`, ...
BUILTINS = (
    ("ext4(x, y)", "a1 a2 a3 b0"), ("ext8(x, y)", "a2 a3 b0 b1"), ("ext12(x, y)", "a3 b0 b1 b2"),
    ("unpacklo32(x, y)", "a0 b0 a1 b1"), ("unpackhi32(x, y)", "a2 b2 a3 b3"),
    ("unpacklo64(x, y)", "a0 a1 b0 b1"), ("unpackhi64(x, y)", "a2 a3 b2 b3"),
    ("uzp1_32(x, y)", "a0 a2 b0 b2"), ("uzp2_32(x, y)", "a1 a3 b1 b3"),
)
FIRST_LINE = 8  # of the statements below


def names(short):
    """`a1 b0` as the trace writes it: `a[1], b[0]`."""
    return ", ".join(f"{w[0]}[{w[1:]}]" for w in short.split())


def layout_source(builtins, wrong=None):
    """A function that writes, for each builtin, the four words the Quickstart says it gives; with
    `wrong`, statement `wrong` takes its two operands the other way round."""
    spec = ", ".join(f"{w[0]}[{w[1:]}]" for _, lanes in builtins for w in lanes.split())
    body = "".join(
        f"    out.u32x4({16 * k}) := {call.replace('(x, y)', '(y, x)') if k == wrong else call}\n"
        for k, (call, _) in enumerate(builtins))
    return (f"def lay(a, b) {{ [{spec}] }}\n"
            f"fn f(out: {16 * len(builtins)} bytes, a: 16 bytes, b: 16 bytes)\n"
            "    requires disjoint(out, a, b, 1)\n"
            "    ensures out = bytes_of(lay(words(a), words(b)))\n"
            "{\n"
            "    let x: u32x4 := a.u32x4(0)\n"
            "    let y: u32x4 := b.u32x4(0)\n" + body + "}\n")


def lane_rows(target):
    """The rows of a table whose meaning is a list of lanes of its operands: (name, text, lanes)."""
    out = []
    with open(TABLES[target], encoding="utf-8") as f:
        for line in f:
            cols = [c.strip() for c in line.split("|")]
            if len(cols) == 4 and cols[3].startswith("X = lanes("):
                lanes = [w.strip() for w in cols[3][len("X = lanes("):-1].split(",")]
                assert all(re.fullmatch(r"[YZ]\.[0-3]", w) for w in lanes) and len(lanes) == 4, cols
                out.append((cols[0], cols[1], lanes))
    return out


def instance(text, target, x=2, y=0, z=1):
    """A row's text with registers `x`, `y`, `z` for its X, Y, Z."""
    reg = BLOCK[target][3]
    for letter, n in (("X", x), ("Y", y), ("Z", z)):
        text = text.replace(f"{reg}{letter}", f"{reg}{n}")
    return text


class LaneTraceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_lane_trace_")
        cls.n = 0

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def path(self, src_text):
        type(self).n += 1
        p = os.path.join(self.td, f"t{self.n}.ode")
        with open(p, "w") as f:
            f.write(src_text)
        return p

    def advise(self, src_text, arch, fn="f"):
        """What `ode advise --lanes` says: (the lines of the trace, the lines about a counterexample)."""
        text = ode_tool.run_advise(self.path(src_text), fn_name=fn, target=arch, show_lanes=True)["lanes_text"]
        lines = text.splitlines()
        k = next(i for i, l in enumerate(lines) if l.startswith("counterexample ("))
        return lines[:k], lines[k:]

    def events(self, trace, arch, fn="f"):
        """(source line, statement, lanes) of each line of a trace, after its heading."""
        self.assertEqual(trace[0], HEADING % (fn, arch))
        got = []
        for line in trace[1:]:
            m = EVENT.match(line)
            self.assertIsNotNone(m, line)
            self.assertTrue(m.group(3).startswith(BLOCK[arch][3]), line)
            got.append((int(m.group(1)), m.group(2), m.group(4)))
        return got

    def pack(self, src_text, arch):
        """Pack `f`: ("shown", None) or (the reason of the refusal, its note)."""
        p = self.path(src_text)
        try:
            res = ode_audit.pack_verified(p, None, p + ".o", p + ".proof", fn_name="f", target=arch, c_abi=True, verifier="both")
        except ode_audit.PackProofError as e:
            return str(e.reason), str(e.extra_note or "")
        for v in VERIFIERS:
            self.assertTrue(res["verifiers"][v]["ok"], (arch, v))
        return res["verdict"], None

    def one_instruction(self, text, arch, load1=None):
        head, loads, store, _ = BLOCK[arch]
        src = (ONE_INSTRUCTION.replace("HEAD", head).replace("LOAD0", loads[0]).replace("LOAD1", load1 or loads[1])
               .replace("INSTRUCTION", text).replace("STORE", store))
        trace, _ = self.advise(src, arch)
        return self.events(trace, arch)

    def test_01_each_row_that_moves_words_is_traced_and_one_that_computes_is_not(self):
        loads = {"x86_64": [(6, "vmovdqu xmm0, [rsi]", names("a0 a1 a2 a3")), (7, "vmovdqu xmm1, [rdx]", names("b0 b1 b2 b3"))],
                 "arm64": [(6, "ldr q0, [x1]", names("a0 a1 a2 a3")), (7, "ldr q1, [x2]", names("b0 b1 b2 b3"))]}
        seen = {}
        for arch in ARCHES:
            rows = lane_rows(arch)
            seen[arch] = [name for name, _, _ in rows]
            for name, text, lanes in rows:
                with self.subTest(arch=arch, row=name):
                    insn = instance(text, arch)
                    want = ", ".join(f"{'a' if w[0] == 'Y' else 'b'}[{w[2]}]" for w in lanes)
                    self.assertEqual(self.one_instruction(insn, arch), loads[arch] + [(8, insn, want)])
        # the table's rows of that kind are these, AArch64's `ext` among them
        self.assertEqual(seen["x86_64"], ["unpckldq", "unpckhdq", "unpcklqdq", "palignr4", "palignr8", "palignr12"])
        self.assertEqual(seen["arm64"], ["uzp1_4s", "uzp2_4s", "zip1_4s", "zip2_4s", "zip1_2d", "zip2_2d", "ext_4", "ext_8", "ext_12"])
        # other rows that move words; the lanes are the Quickstart's (`shuf32`, `shufps`, `blend32`)
        moves = {
            "x86_64": (("vmovdqa xmm2, xmm0", "a0 a1 a2 a3"), ("vpshufd xmm2, xmm0, 27", "a3 a2 a1 a0"),
                       ("vshufps xmm2, xmm0, xmm1, 68", "a0 a1 b0 b1"), ("vpblendd xmm2, xmm0, xmm1, 5", "b0 a1 b2 a3")),
            "arm64": (("orr v2.16b, v0.16b, v0.16b", "a0 a1 a2 a3"), ("ld1 {v2.4s}, [x2]", "b0 b1 b2 b3")),
        }
        computes = {"x86_64": ("vpaddd xmm2, xmm0, xmm1", "vpxord xmm2, xmm0, xmm1", "vprord xmm2, xmm0, 16", "vpslld xmm2, xmm0, 8"),
                    "arm64": ("add v2.4s, v0.4s, v1.4s", "eor v2.16b, v0.16b, v1.16b", "rev32 v2.8h, v0.8h", "shl v2.4s, v0.4s, 8",
                              "sha256su0 v0.4s, v1.4s")}
        for arch in ARCHES:
            for insn, lanes in moves[arch]:
                with self.subTest(arch=arch, moves=insn):
                    self.assertEqual(self.one_instruction(insn, arch), loads[arch] + [(8, insn, names(lanes))])
            for insn in computes[arch]:
                with self.subTest(arch=arch, computes=insn):
                    self.assertEqual(self.one_instruction(insn, arch), loads[arch])
        # sixteen lanes where the instruction names a 512-bit register; `vzeroupper`, which changes the
        # upper lanes of every register and the lower four of none, gives no line
        wide = """\
fn f(out: 64 bytes, a: 64 bytes, b: 64 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = a
    stack 0
for x86_64 needs avx512 {
    vmovdqu32 zmm0, [rsi]
    vmovdqu32 zmm1, [rdx]
    vpunpckldq zmm2, zmm0, zmm1
    vmovdqu32 [rdi], zmm2
    vzeroupper
    ret
}
"""
        trace, _ = self.advise(wide, "x86_64")
        got = []
        for line in trace[1:]:
            m = EVENT.match(line)
            got.append((int(m.group(1)), m.group(2), m.group(3), m.group(4)))
        quarters = ", ".join(f"a[{4 * q}], b[{4 * q}], a[{4 * q + 1}], b[{4 * q + 1}]" for q in range(4))
        self.assertEqual(got, [
            (6, "vmovdqu32 zmm0, [rsi]", "zmm0", ", ".join(f"a[{i}]" for i in range(16))),
            (7, "vmovdqu32 zmm1, [rdx]", "zmm1", ", ".join(f"b[{i}]" for i in range(16))),
            (8, "vpunpckldq zmm2, zmm0, zmm1", "zmm2", quarters),
        ])

    def test_02_code_shown_to_write_a_layout_is_traced_as_moving_just_those_words(self):
        src = layout_source(BUILTINS)
        for arch in ARCHES:
            self.assertEqual(self.pack(src, arch), ("shown", None), arch)
            trace, _ = self.advise(src, arch)
            want = [(6, "let x: u32x4 := a.u32x4(0)", names("a0 a1 a2 a3")), (7, "let y: u32x4 := b.u32x4(0)", names("b0 b1 b2 b3"))]
            want += [(FIRST_LINE + k, f"out.u32x4({16 * k}) := {call}", names(lanes)) for k, (call, lanes) in enumerate(BUILTINS)]
            self.assertEqual(self.events(trace, arch), want, arch)

    def test_03_a_refusal_of_vector_code_has_the_counterexample_and_then_the_trace(self):
        for arch in ARCHES:
            for k, (call, lanes) in enumerate(BUILTINS):
                with self.subTest(arch=arch, wrong=call):
                    src = layout_source(BUILTINS, wrong=k)
                    reason, note = self.pack(src, arch)
                    self.assertTrue(reason.startswith("refused with a proof: concrete execution disagrees with contract (output `out["), reason)
                    lines = note.splitlines()
                    self.assertRegex(lines[0], r"^counterexample \(f, FALSE on probe #\d+\):$")
                    at = lines.index(HEADING % ("f", arch))
                    self.assertTrue(all(not EVENT.match(l) for l in lines[:at]))
                    got = self.events(lines[at:], arch)
                    # the code's words, not the contract's: the two operands the other way round
                    swapped = names(lanes.translate(str.maketrans("ab", "ba")))
                    self.assertNotEqual(swapped, names(lanes))
                    self.assertEqual(got[2 + k], (FIRST_LINE + k, f"out.u32x4({16 * k}) := {call.replace('(x, y)', '(y, x)')}", swapped))
                    self.assertEqual(len(got), 2 + len(BUILTINS))
                    for j, (other, right) in enumerate(BUILTINS):
                        if j != k:
                            self.assertEqual(got[2 + j][2], names(right))
            # what `ode pack` prints is the refusal and then that note
            p = self.path(layout_source(BUILTINS, wrong=0))
            said = io.StringIO()
            with contextlib.redirect_stdout(said):
                rc = ode_tool.main(["pack", p, "--c-abi", "--fn", "f", "--target", arch, "--out", p + ".o", "--proof", p + ".proof"])
            self.assertEqual(rc, 1)
            _, note = self.pack(layout_source(BUILTINS, wrong=0), arch)
            self.assertIn("refused with a proof: concrete execution disagrees with contract", said.getvalue())
            self.assertTrue(said.getvalue().endswith(note + "\n"), said.getvalue()[-300:])
            self.assertIn(f"  line {FIRST_LINE:4d} | out.u32x4(0) := ext4(y, x)", note)
        # the Quickstart says so where it says what to do about the verdict, in both its forms
        for name in ("docs/QUICKSTART.md", "paper/quickstart.typ"):
            with open(os.path.join(ROOT, name), encoding="utf-8") as f:
                text = f.read()
            self.assertIn("printed failing input; vector code also gets a lane trace (where each input word went).", text, name)
            self.assertNotIn("run `ode advise --lanes", text, name)

    # one statement of two is run, by a number among the arguments; the contract wants the other's words
    BY_NUMBER = """\
def pick(a, k) { if k == 2 then [a[1], a[2], a[3], a[4]] else a[0..4] }
fn f(out: 16 bytes, a: 32 bytes, k: u64)
    requires k <= 3, disjoint(out, a, 1)
    ensures out = bytes_of(pick(words(a), k))
    trace depends on k
{
    let x: u32x4 := a.u32x4(0)
    let y: u32x4 := a.u32x4(16)
    if k == 2 {
        out.u32x4(0) := ext4(y, x)
    } else {
        out.u32x4(0) := x
    }
}
"""

    def test_04_the_trace_is_of_the_run_the_counterexample_was_found_on(self):
        for arch in ARCHES:
            reason, note = self.pack(self.BY_NUMBER, arch)
            self.assertTrue(reason.startswith("refused with a proof: concrete execution disagrees with contract"), reason)
            lines = note.splitlines()
            # the probes take k from 0, 1, 0, 1, 2: the fifth is the first with k == 2
            self.assertEqual(lines[0], "counterexample (f, FALSE on probe #5):")
            self.assertIn(", k=2", lines[2])
            got = self.events(lines[lines.index(HEADING % ("f", arch)):], arch)
            self.assertEqual(got, [(7, "let x: u32x4 := a.u32x4(0)", names("a0 a1 a2 a3")), (8, "let y: u32x4 := a.u32x4(16)", names("a4 a5 a6 a7")),
                                   (10, "out.u32x4(0) := ext4(y, x)", names("a5 a6 a7 a0"))])
            # the right code is shown, so the contract is one that code can meet
            self.assertEqual(self.pack(self.BY_NUMBER.replace("ext4(y, x)", "ext4(x, y)"), arch), ("shown", None))

    def test_05_advise_gives_the_same_lines_and_looks_as_far_for_a_counterexample(self):
        for arch in ARCHES:
            for src in (layout_source(BUILTINS, wrong=3), self.BY_NUMBER):
                _, note = self.pack(src, arch)
                lines = note.splitlines()
                at = lines.index(HEADING % ("f", arch))
                trace, found = self.advise(src, arch)
                self.assertEqual(trace, lines[at:])
                self.assertEqual(found, lines[:at])

    WITHOUT_VECTORS = """\
fn f(a: u64) -> u64
    requires a <= 1000
    returns a + 1
    trace depends on a
{
    return a + 2
}
"""
    ONLY_COMPUTES = """\
def twice(a) { [a[0] + a[0], a[1] + a[1], a[2] + a[2], a[3] + a[3]] }
fn f(out: 16 bytes, a: 16 bytes)
    requires disjoint(out, a, 1)
    ensures out = bytes_of(twice(words(a)))
{
    out.u32x4(0) := a.u32x4(0) +% a.u32x4(0)
}
"""

    def test_06_no_trace_where_no_vector_register_gets_a_word_of_an_argument(self):
        for arch in ARCHES:
            reason, note = self.pack(self.WITHOUT_VECTORS, arch)
            self.assertTrue(reason.startswith("refused with a proof: concrete execution disagrees with contract (return value"), reason)
            self.assertTrue(note.startswith("counterexample (f, FALSE on probe #1):"))
            self.assertNotIn("lane", note)
            self.assertEqual(len(note.splitlines()), 5)
            trace, found = self.advise(self.WITHOUT_VECTORS, arch)
            self.assertEqual(trace, [f"SIMD lane trace (f, {arch}): no instruction leaves a word of an argument in a vector register"])
            self.assertEqual(found, note.splitlines())
            # a load is a move: the line of the trace is the load's, and the sum gives none
            self.assertEqual(self.pack(self.ONLY_COMPUTES, arch), ("shown", None))
            trace, found = self.advise(self.ONLY_COMPUTES, arch)
            got = self.events(trace, arch)
            self.assertEqual({(l, s, w) for l, s, w in got}, {(6, "out.u32x4(0) := a.u32x4(0) +% a.u32x4(0)", names("a0 a1 a2 a3"))})
            self.assertEqual(found, ["counterexample (f): none found on 16 concrete probe input(s) "
                                     "(code matched contract functionally; check loop place, trace clause, or proof)"])

    CALLED = """\
def lay(a, b) { [a[1], a[2], a[3], b[0]] }
fn mix(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = bytes_of(lay(words(a), words(b)))
{
    let x: u32x4 := a.u32x4(0)
    let y: u32x4 := b.u32x4(0)
    out.u32x4(0) := ext4(y, x)
}
fn f(out: 16 bytes, p: 16 bytes, q: 16 bytes)
    requires disjoint(out, p, q, 1)
    ensures out = bytes_of(lay(words(p), words(q)))
{
    mix(out, p, q)
}
"""

    def test_07_an_instruction_of_a_function_that_is_called_is_traced(self):
        for arch in ARCHES:
            reason, note = self.pack(self.CALLED, arch)
            self.assertTrue(reason.startswith("refused with a proof: concrete execution disagrees with contract"), reason)
            lines = note.splitlines()
            got = self.events(lines[lines.index(HEADING % ("f", arch)):], arch)
            # the lines are the called function's; the words are named as the arguments of `f`
            self.assertEqual(got, [(6, "let x: u32x4 := a.u32x4(0)", "p[0], p[1], p[2], p[3]"), (7, "let y: u32x4 := b.u32x4(0)", "q[0], q[1], q[2], q[3]"),
                                   (8, "out.u32x4(0) := ext4(y, x)", "q[1], q[2], q[3], p[0]")])
            self.assertEqual(self.pack(self.CALLED.replace("ext4(y, x)", "ext4(x, y)"), arch), ("shown", None))

    def built(self, src_text, arch, fn="f"):
        """The decoded programs, the contract's text and the line maps of a source, as `ode advise` makes them."""
        p = self.path(src_text)
        target, compiled = ode_tool.compile_source(p, None, target=arch)
        with open(p, encoding="utf-8") as f:
            parsed = ode_unified.parse_unified(f.read(), p)
        spec_text, _ = ode_unified.extract_spec(parsed, target_key=target, fn_name=fn, include_calling=True, src=p)
        progs, lmaps = {}, {}
        for info in compiled:
            op = os.path.join(self.td, f"{info['symbol']}_{self.n}.o")
            with open(op, "wb") as f:
                f.write(info["elf"])
            _, progs[info["symbol"]] = estimate.decode_object(op, info["symbol"], target)
            lmaps[info["symbol"]] = info["line_map"]
        return progs, spec_text, lmaps

    def test_08_a_trace_that_is_cut_or_stops_early_says_so(self):
        def loads(n):
            return ("fn f(out: 16 bytes, a: 1024 bytes)\n    requires disjoint(out, a, 1)\n    ensures out = a[0..16]\n{\n"
                    "    var acc: u32x4 := a.u32x4(0)\n"
                    f"    for i in 1..{n} unroll {{\n        acc := a.u32x4(16 * i)\n    }}\n"
                    "    out.u32x4(0) := acc\n}\n")
        for arch in ARCHES:
            trace, _ = self.advise(loads(48), arch)
            self.assertEqual(len(self.events(trace, arch)), 48)
            trace, _ = self.advise(loads(49), arch)
            self.assertTrue(any("middle instruction(s) omitted" in ln for ln in trace))
            got = self.events([ln for ln in trace if "middle instruction" not in ln], arch)
            self.assertEqual(len(got), 48)
            self.assertEqual(got[0], (5, "var acc: u32x4 := a.u32x4(0)", names("a0 a1 a2 a3")))
            self.assertEqual(got[47], (7, "acc := a.u32x4(16 * i)", ", ".join(f"a[{4 * 48 + j}]" for j in range(4))))
            # a run that does not reach the end says where it stopped; what it gave before stands
            progs, spec_text, lmaps = self.built(layout_source(BUILTINS[:2]), arch)
            whole = refute_conc.lane_trace(progs, "f", spec_text, arch, lmaps)
            self.assertEqual(len(self.events(whole, arch)), 4)
            for steps, events in ((1, 1), (2, 2), (3, 3)):
                cut = refute_conc.lane_trace(progs, "f", spec_text, arch, lmaps, max_steps=steps)
                self.assertEqual(cut[:-1], whole[:1 + events])
                self.assertEqual(cut[-1], f"  ... (the run did not reach its end: hit max_steps ({steps}))")
            self.assertEqual(refute_conc.lane_trace(progs, "f", spec_text, arch, lmaps, max_steps=0), [])

    def test_09_random_programs_of_the_rows_that_move_lanes(self):
        seeds = int(os.environ.get("ODE_LANE_TRACE_SEEDS", "12"))
        for arch in ARCHES:
            rows = lane_rows(arch)
            head, loads, store, reg = BLOCK[arch]
            for seed in range(seeds):
                rng = random.Random(1000 * seed + len(arch))
                model = {0: [f"a[{i}]" for i in range(4)], 1: [f"b[{i}]" for i in range(4)]}
                body, want = [], [(6, loads[0], ", ".join(model[0])), (7, loads[1], ", ".join(model[1]))]
                for k in range(rng.randrange(1, 14)):
                    name, text, lanes = rng.choice(rows)
                    x, y, z = rng.randrange(0, 6), rng.choice(sorted(model)), rng.choice(sorted(model))
                    insn = instance(text, arch, x, y, z)
                    new = [model[y if w[0] == "Y" else z][int(w[2])] for w in lanes]
                    if new != model.get(x):  # an instruction that leaves its register as it was gives no line
                        want.append((8 + k, insn, ", ".join(new)))
                    model[x] = new
                    body.append(insn)
                src = (ONE_INSTRUCTION.replace("HEAD", head).replace("LOAD0", loads[0]).replace("LOAD1", loads[1])
                       .replace("INSTRUCTION", "\n    ".join(body)).replace("STORE", store.replace("2", "0")))
                trace, _ = self.advise(src, arch)
                self.assertEqual(self.events(trace, arch), want, (arch, seed, body))

    def test_10_the_words_of_every_kind_of_argument_are_named(self):
        kinds = """\
fn f(out: cv, m: block, t: counter, flags: word)
    ensures out = m[0..8]
    stack 0
HEAD
    LOAD
    FROM_T
    FROM_FLAGS
    ret
}
"""
        block = {"x86_64": ("for x86_64 needs avx {", "vmovdqu xmm0, [rsi + 48]", "vmovq xmm1, rdx", "vmovq xmm2, rcx"),
                 "arm64": ("for arm64 {", "ldr q0, [x1, 48]", "fmov d1, x2", "fmov d2, x3")}
        for arch in ARCHES:
            head, load, from_t, from_flags = block[arch]
            src = kinds.replace("HEAD", head).replace("LOAD", load).replace("FROM_T", from_t).replace("FROM_FLAGS", from_flags)
            trace, _ = self.advise(src, arch)
            self.assertEqual(self.events(trace, arch), [
                (5, load, "m[12], m[13], m[14], m[15]"),
                (6, from_t, "lo(t), hi(t), 0x00000000, 0x00000000"),
                (7, from_flags, "flags, 0x00000000, 0x00000000, 0x00000000"),
            ])

    OWN_CALLING = """\
def lay(a, b) { [a[1], a[2], a[3], b[0]] }
fn f(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = bytes_of(lay(words(a), words(b)))
    stack 0
{
    for x86_64 needs avx calling {
        in out = r8, a = r9, b = r10
        preserves rbx, rbp, r12, r13, r14, r15
    } {
        vmovdqu xmm0, [r9]
        vmovdqu xmm1, [r10]
        vpalignr xmm2, xmm1, xmm0, 4
        vmovdqu [r8], xmm2
        ret
    }
    for arm64 calling {
        in out = x9, a = x10, b = x11
        preserves x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29
    } {
        ldr q0, [x10]
        ldr q1, [x11]
        ext v2.16b, v0.16b, v1.16b, 4
        str q2, [x9]
        ret
    }
}
fn g(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = bytes_of(lay(words(a), words(b)))
{
    for x86_64 needs avx stack 8 {
        mov r8, rdi
        mov r9, rsi
        mov r10, rdx
        call f
        ret
    }
    for arm64 stack 16 {
        sub sp, sp, 16
        str x30, [sp, 0]
        mov x9, x0
        mov x10, x1
        mov x11, x2
        bl f
        ldr x30, [sp, 0]
        add sp, sp, 16
        ret
    }
}
"""

    def test_11_advise_passes_the_arguments_as_the_function_s_own_calling_says(self):
        code = {"x86_64": (11, ("vmovdqu xmm0, [r9]", "vmovdqu xmm1, [r10]", "vpalignr xmm2, xmm1, xmm0, 4"), "vpalignr xmm2, xmm0, xmm1, 4"),
                "arm64": (21, ("ldr q0, [x10]", "ldr q1, [x11]", "ext v2.16b, v0.16b, v1.16b, 4"), "ext v2.16b, v1.16b, v0.16b, 4")}
        for arch in ARCHES:
            line, (load_a, load_b, move), other_way = code[arch]
            # the code meets its contract, called as it says: both verifiers show a caller that passes
            # the arguments so and has the same contract
            p = self.path(self.OWN_CALLING)
            res = ode_audit.pack_verified(p, None, p + ".o", p + ".proof", fn_name="g", target=arch, c_abi=True, verifier="both")
            self.assertEqual((res["verdict"], [res["verifiers"][v]["ok"] for v in VERIFIERS]), ("shown", [True, True]), arch)
            trace, found = self.advise(self.OWN_CALLING, arch)
            self.assertEqual(found, ["counterexample (f): none found on 16 concrete probe input(s) "
                                     "(code matched contract functionally; check loop place, trace clause, or proof)"])
            self.assertEqual(self.events(trace, arch), [(line, load_a, names("a0 a1 a2 a3")), (line + 1, load_b, names("b0 b1 b2 b3")),
                                                        (line + 2, move, names("a1 a2 a3 b0"))])
            # and with the two operands the other way round it does not, which the probes find
            self.assertEqual(self.OWN_CALLING.count(move), 1)
            trace, found = self.advise(self.OWN_CALLING.replace(move, other_way), arch)
            self.assertRegex(found[0], r"^counterexample \(f, FALSE on probe #\d+\):$")
            self.assertEqual(found[1], "  why:      output `out[0]` (word 0, 4/4 words differ) disagrees with contract")
            self.assertEqual(self.events(trace, arch)[2], (line + 2, other_way, names("b1 b2 b3 a0")))

    # eight parameters: on x86-64 the C ABI has registers for six
    EIGHT = """\
def lay(a, b) { [a[1], a[2], a[3], b[0]] }
fn h(out: 16 bytes, a: 16 bytes, n0: u64, n1: u64, n2: u64, n3: u64, n4: u64, b: 16 bytes)
    requires disjoint(out, a, b, 1), n0 <= 1, n1 <= 1, n2 <= 1, n3 <= 1, n4 <= 1
    ensures out = bytes_of(lay(words(a), words(b)))
{
    let x: u32x4 := a.u32x4(0)
    let y: u32x4 := b.u32x4(0)
    out.u32x4(0) := ext4(x, y)
}
fn f(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = bytes_of(lay(words(a), words(b)))
{
    h(out, a, 0, 0, 0, 0, 0, b)
}
"""

    def test_12_a_function_of_more_parameters_than_the_c_abi_has_registers_for(self):
        for arch in ARCHES:
            self.assertEqual(self.pack(self.EIGHT, arch), ("shown", None), arch)
            trace, found = self.advise(self.EIGHT, arch, fn="h")
            self.assertEqual(found, ["counterexample (h): none found on 16 concrete probe input(s) "
                                     "(code matched contract functionally; check loop place, trace clause, or proof)"])
            self.assertEqual(self.events(trace, arch, fn="h"), [
                (6, "let x: u32x4 := a.u32x4(0)", names("a0 a1 a2 a3")), (7, "let y: u32x4 := b.u32x4(0)", names("b0 b1 b2 b3")),
                (8, "out.u32x4(0) := ext4(x, y)", names("a1 a2 a3 b0"))])
            trace, found = self.advise(self.EIGHT.replace("ext4(x, y)", "ext4(y, x)"), arch, fn="h")
            self.assertRegex(found[0], r"^counterexample \(h, FALSE on probe #\d+\):$")
            self.assertEqual(self.events(trace, arch, fn="h")[2], (8, "out.u32x4(0) := ext4(y, x)", names("b1 b2 b3 a0")))

    def test_13_where_no_run_can_be_made_that_is_what_is_said(self):
        two_cvs = """\
fn f(out: 2 cvs, h: cv)
    ensures out = h ++ h
    stack 0
{
    for x86_64 needs avx {
        vmovdqu xmm0, [rsi]
        vmovdqu [rdi], xmm0
        ret
    }
    for arm64 {
        ldr q0, [x1]
        str q0, [x0]
        ret
    }
}
"""
        for arch in ARCHES:
            text = ode_tool.run_advise(self.path(two_cvs), fn_name="f", target=arch, show_lanes=True)["lanes_text"]
            self.assertEqual(text, "counterexample (f): skipped (contract argument kind not supported by quick refuter)")
        # an argument with no register: the contract of `h` above without its `calling`, on x86-64
        progs, spec_text, lmaps = self.built(self.EIGHT, "x86_64", fn="h")
        self.assertEqual(len(refute_conc.lane_trace(progs, "h", spec_text, "x86_64", lmaps)), 4)
        at, end = spec_text.index("    calling {"), spec_text.index("}\n", spec_text.index("    calling {")) + 2
        bare = spec_text[:at] + spec_text[end:]
        self.assertNotIn("calling", bare)
        self.assertIsNone(refute_conc.lane_trace(progs, "h", bare, "x86_64", lmaps))
        self.assertEqual(refute_conc.refute_function(progs, "h", bare, "x86_64"),
                         {"status": "skipped", "reason": "custom calling convention exceeds C-ABI arg registers", "cases_run": 0})
        # and a function the contract's text does not have
        self.assertIsNone(refute_conc.lane_trace(progs, "no_such", spec_text, "x86_64", lmaps))


if __name__ == "__main__":
    unittest.main()
