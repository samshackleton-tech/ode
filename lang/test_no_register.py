"""A variable without a register is reported with every other one, and with one way to make them fit.

A `let` or a `var` is a register, and the compiler puts nothing on the stack by itself: where a function has
more values alive at once than the machine has registers for, it stops, and the coder writes `stack` before
the declarations that are to live in memory. The refusal named ONE variable. Of the stored attempts of the
last suite that stop there, the median needs four declarations changed, and the round after such a stop was
the same stop again as often as anything else. What is tested, on x86-64 (which has 12 registers for the
variables of a function, 6 of them kept across a call, and 14 for vectors of four lanes):

- test_01: sixteen variables alive at once: the refusal gives the declarations to put on the stack, as many
  as do not fit and no more; written so, the source is lowered and `shown`; with any one of them left where
  it was, it is refused again; one that is on the stack already is not given; the function's record keeps
  the source's lines, not what it was lowered to with declarations moved;
- test_02: the counter of a `for` is called that, here, in a branch, and where it is alive with another
  variable, and is never among the declarations to move (there is none of it to write `stack` before);
- test_03: a local of an `inline fn` has no declaration in the function it is used in: another is moved, also
  where it is the least used;
- test_04: where every register holds a parameter and nothing of the function can be moved, the refusal says
  so; what it says of a number parameter is `shown` when done; a parameter that is a run of bytes is not
  offered for the stack (a stack variable cannot be indexed), here and where it is a parameter that has no
  register; where the variable itself is the one thing that can be moved, it is; where nothing at all can be
  moved (six runs of bytes), no stack is spoken of;
- test_05: where the contract's `stack` has no room for what does not fit, the refusal says that at once,
  with both numbers; with room, the declarations are given; where the search for them is stopped, that is
  said, and none are given;
- test_06: a refusal that waited behind the registers is said in the same report;
- test_07: of the variables that can be moved, the least used are taken: not the one a loop writes;
- test_08: vectors: the same, and `shown`;
- test_09: every function's refusal is said at once; a function is lowered against what the function it calls
  will be once its declarations are moved, so the two reports hold together, and a caller that will fit is
  not reported; where a called function does not compile at all, the caller's report says what it was worked
  out without; the refusal of a function of another file is not mixed with the source's own;
- test_10: random functions: what a report says to do can be done, and then no variable is without a register;
- test_11: two declarations of one name, on two lines (in two branches, in two blocks): each is given by its
  line, and only the one meant is moved;
- test_12: a body written for one machine is reported as one written for both;
- test_14: so also where other functions are refused: the refusal of a body written for one machine comes
  with theirs, the same refusals as with every body written for both machines (it used to come alone, and
  the others a round later); both sets of declarations are given, and written, the source is `shown`; the
  refused body of the other machine is still said;
- test_13: how many registers there are for variables, found by trying, is what the refusal's note, the
  Quickstart and the specification of the high-level language say.
"""
import os
import random
import re
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)

import ode_audit
import ode_hl
import ode_unified

X86 = "x86_64"
N_SEEDS = int(os.environ.get("ODE_NO_REGISTER_SEEDS", "40"))
NO_REGISTER = "has no free register"
# (the second form is of a function that then stops at another refusal, which follows the declarations)
HEAD = re.compile(r"(?m)^  (\d+) declarations? on the stack (?:makes? every variable of fn `(\w+)` fit \(checked by lowering it so\)"
                  r"|gives? every variable of fn `(\w+)` a register):$")
ONE = re.compile(r"^    line (\d+): `stack\((x86_64|arm64)\) (let|var) (\w+)`$")
# registers of x86-64 that hold the variables of a function: the sixteen, less the stack pointer and the three
# the lowering keeps for the values of expressions
X86_REGISTERS = 16 - 1 - 3
X86_VECTORS = 16 - 2


def said(text, arch, entry):
    """What the compiler says of the source for this machine: None where it lowers it."""
    try:
        parsed = ode_unified.parse_unified(text, "t.ode", c_abi_fn=entry)
        ode_unified.target_source_view(parsed, arch, "t.ode")
        return None
    except ode_unified.UnifiedErr as exc:
        return str(exc)


def recipes(report):
    """The declarations a report says to put on the stack: {function: [(line, machine, `let` or `var`, name)]}."""
    out, lines = {}, report.split("\n")
    for k, line in enumerate(lines):
        m = HEAD.match(line)
        if not m:
            continue
        got = []
        for nxt in lines[k + 1:]:
            one = ONE.match(nxt)
            if not one:
                break
            got.append((int(one.group(1)), one.group(2), one.group(3), one.group(4)))
        fn = m.group(2) or m.group(3)
        assert len(got) == int(m.group(1)), (m.group(0), got)
        assert fn not in out, report
        out[fn] = got
    return out


def at(text, piece):
    """The number of the first line of the source that has this piece."""
    return next(k for k, line in enumerate(text.split("\n"), 1) if piece in line)


def moved(text, declarations):
    """The source with `stack(MACHINE) ` written before each of the declarations, as the report says to."""
    lines = text.split("\n")
    for line, arch, role, name in declarations:
        was = lines[line - 1]
        now, n = re.subn(rf"\b{role}\s+{re.escape(name)}\b", f"stack({arch}) {role} {name}", was, count=1)
        assert n == 1 and not re.search(r"\bstack\b", was), (line, role, name, was)
        lines[line - 1] = now
    return "\n".join(lines)


def shown(case, text, arch, entry):
    with tempfile.TemporaryDirectory(prefix="ode_noreg_") as td:
        path = os.path.join(td, "t.ode")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        res = ode_audit.pack_verified(path, None, os.path.join(td, "o.o"), os.path.join(td, "o.proof"),
                                      fn_name=entry, target=arch, c_abi=True, verifier="both")
    case.assertEqual(res["verdict"], "shown", f"{entry}/{arch}")
    case.assertEqual({k: v["ok"] for k, v in res["verifiers"].items()}, {"odeverify": True, "verify2": True}, f"{entry}/{arch}")


def sixteen(stack="", extra="", n=16):
    decl = "".join(f"    var a{k} := x + {k}\n" for k in range(1, n + 1))
    ret = " + ".join(f"(a{k} - a{k})" for k in range(1, n + 1))
    return f"""fn f(x: u64) -> u64
    requires x <= 10
    returns x
    trace depends on x
{stack}{{
{decl}{extra}    return x + {ret}
}}
"""


def counted(n_a=9):
    decl = "".join(f"    var a{k} := x + {k}\n" for k in range(1, n_a + 1))
    ret = " + ".join(f"(a{k} - a{k})" for k in range(1, n_a + 1))
    return f"""fn g(n: u64, x: u64) -> u64
    requires n <= 4, x <= 10
    returns x
    trace depends on n
{{
{decl}    var s := 0
    for i in 0..n
        maintains s == 0
    {{
        s := s + (a1 - a1)
    }}
    return x + s + {ret}
}}
"""


_A10 = " + ".join(f"(a{k} - a{k})" for k in range(1, 11))
COUNTER_IN_A_BRANCH = counted().replace("""    for i in 0..n
        maintains s == 0
    {
        s := s + (a1 - a1)
    }
""", """    if n > 0 {
        for i in 0..n
            maintains s == 0
        {
            s := s + (a1 - a1)
        }
    }
""")

# the counter of the outer loop is alive where the thirteenth variable is declared
COUNTER_ALIVE = """fn g(n: u64, x: u64) -> u64
    requires n <= 4, x <= 10
    returns x
    trace depends on n
{
    var s := 0
    for i in 0..n
        maintains s == 0
    {
""" + "".join(f"        var a{k} := x + {k}\n" for k in range(1, 11)) + """\
        s := s + (i - i) + """ + " + ".join(f"(a{k} - a{k})" for k in range(1, 11)) + """
    }
    return x + s
}
"""

INLINE_LOCAL = """inline fn bump(v: u64, var r: u64) {
    let t := v + 1
    r := r + t + 1
}
fn f(x: u64) -> u64
    requires x <= 10
    returns x + 2
    trace depends on x
{
""" + "".join(f"    var a{k} := x + {k}\n" for k in range(1, 11)) + """\
    var r: u64 := 0
    bump(x, r)
    return r + (x - x) + """ + _A10 + """
}
"""
# the same with the ten read in one statement more: `t` is the least used of what is alive there
INLINE_LOCAL_LEAST_USED = INLINE_LOCAL.replace("    var r: u64 := 0\n", f"    var r: u64 := {_A10}\n")

LEAF = """fn leaf(x: u64) -> u64
    requires x <= 100
    returns x + 1
    trace depends on x
{
    var a := x + 1
    var b := a + 1
    var c := b + 1
    var d := c + 1
    var e := d + 1
    var f := e + 1
    let g := (a - a) + ((b - b) + (c - c))
    return x + 1 + g + (d - d) + (e - e) + (f - f)
}
"""
# six parameters alive across a call that keeps six registers, and the loop's counter
ALL_PARAMETERS = LEAF + """fn h(p1: u64, p2: u64, p3: u64, p4: u64, p5: u64, p6: u64) -> u64
    requires p1 <= 9, p2 <= 9, p3 <= 4, p4 <= 9, p5 <= 9, p6 <= 9
    returns p1 + p2 + p4 + p5 + p6
    trace depends on p3
{
    for i in 0..p3 {
        let t := leaf(i)
    }
    return p1 + p2 + p4 + p5 + p6
}
"""
A_BUFFER = LEAF + """fn h(buf: n bytes, n: number, p3: u64, p4: u64, p5: u64, p6: u64) -> u64
    requires n >= 1, n <= 8, p3 <= 4, p4 <= 9, p5 <= 9, p6 <= 9
    returns buf[0] + n + p4 + p5 + p6
    trace depends on p3
{
    for i in 0..p3 {
        let t := leaf(i)
    }
    return buf[0] + n + p4 + p5 + p6
}
"""

# the same, with a variable of the function's own as the one value more
ONLY_ITSELF = ALL_PARAMETERS.replace("""    for i in 0..p3 {
        let t := leaf(i)
    }
""", """    var j := 0
    while j < p3
        maintains j <= p3
        decreases p3 - j
    {
        let t := leaf(j)
        j := j + 1
    }
""")
# eight parameters alive across a call, in a function another calls: four registers are left for six of them
A_PARAMETER = LEAF + """fn big(a: n bytes, n: number, p3: u64, p4: u64, p5: u64, p6: u64, p7: u64, p8: u64) -> u64
    requires n >= 1, n <= 8, p3 <= 4, p4 <= 9, p5 <= 9, p6 <= 9, p7 <= 9, p8 <= 9
    returns a[0] + n + p4 + p5 + p6 + p7 + p8
    trace depends on p3
{
    for i in 0..p3 {
        let t := leaf(i)
    }
    return a[0] + n + p4 + p5 + p6 + p7 + p8
}
fn top(a: n bytes, n: number) -> u64
    requires n >= 1, n <= 8
    returns a[0] + n + 5
    trace depends on n
{
    return big(a, n, 1, 1, 1, 1, 1, 1)
}
"""

# six runs of bytes alive across a call: nothing here can be put on the stack
_RUNS = ", ".join(f"b{k}: 8 bytes" for k in range(1, 7))
_READ = " + ".join(f"b{k}[0]" for k in range(1, 7))
SIX_RUNS = LEAF + f"""fn h({_RUNS}) -> u64
    returns {_READ}
    trace depends on b1
{{
    for i in 0..4 {{
        let t := leaf(i)
    }}
    return {_READ}
}}
"""
SIX_RUNS_AND_ONE = SIX_RUNS.replace("""    for i in 0..4 {
        let t := leaf(i)
    }
""", """    var j := 0
    while j < 4
        maintains j <= 4
        decreases 4 - j
    {
        let t := leaf(j)
        j := j + 1
    }
""")
_RUNS8 = ", ".join(f"b{k}: 8 bytes" for k in range(1, 9))
_READ8 = " + ".join(f"b{k}[0]" for k in range(1, 9))
EIGHT_RUNS = LEAF + f"""fn big({_RUNS8}) -> u64
    returns {_READ8}
    trace depends on b1
{{
    for i in 0..4 {{
        let t := leaf(i)
    }}
    return {_READ8}
}}
fn top(b: 8 bytes) -> u64
    returns 8 * b[0]
    trace depends on b
{{
    return big(b, b, b, b, b, b, b, b)
}}
"""

# `t` is declared in each branch, and is the least used of what is alive there
TWO_OF_ONE_NAME = """fn f(x: u64) -> u64
    requires x <= 10
    returns x
    trace depends on x
{
""" + "".join(f"    var a{k} := x + {k}\n" for k in range(1, 11)) + f"""\
    var r := {_A10}
    if x == 0 {{
        var t := x + 1
        r := r + t - 1
    }} else {{
        var t := x + 2
        r := r + t - 2
    }}
    return r + (x - x) + {_A10}
}}
"""

# ten values used once at the end; one a loop adds to; the loop's counter
LEAST_USED = """fn f(n: u64, x: u64) -> u64
    requires n <= 4, x <= 10
    returns x
    trace depends on n
{
""" + "".join(f"    var c{k} := x + {k}\n" for k in range(1, 11)) + """\
    var acc := 0
    for i in 0..n
        maintains acc == 0
    {
        acc := acc + (i - i)
    }
    return x + acc + """ + " + ".join(f"(c{k} - c{k})" for k in range(1, 11)) + """
}
"""
# the same in two blocks, one after the other
TWO_BLOCKS = TWO_OF_ONE_NAME.replace("    if x == 0 {\n", "    {\n").replace("    } else {\n", "    }\n    {\n").replace(
    "        r := r + t - 2\n", "        r := r + t - 2 - x\n")

_C10 = " + ".join(f"(c{k} - c{k})" for k in range(1, 11))
# ten values each read in two statements; one that is written in a loop and read nowhere else
ONLY_IN_A_LOOP = """fn f(n: u64, x: u64) -> u64
    requires n <= 4, x <= 10
    returns x
    trace depends on n
{
""" + "".join(f"    var c{k} := x + {k}\n" for k in range(1, 11)) + f"""\
    var r := {_C10}
    var acc := 0
    for i in 0..n
        maintains acc == 0
    {{
        acc := acc + (i - i)
    }}
    return x + r + {_C10}
}}
"""


def vectors(n=16):
    decl = "".join(f"    let v{k}: u32x4 := inp.u32x4({16 * (k - 1)})\n" for k in range(1, n + 1))
    stores = "".join(f"    out.u32x4({16 * (k - 1)}) := v{k}\n" for k in range(1, n + 1))
    words = ", ".join(f"w[{j}]" for j in range(4 * n))
    return f"""def idw(w) {{ [ {words} ] }}
fn v(out: {16 * n} bytes, inp: {16 * n} bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(idw(words(inp)))
{{
{decl}{stores}}}
"""


def vector_callee(n_b=9):
    """`one` has sixteen vectors and next to no scalars; `top` has ten scalars alive across its call of `one`."""
    decl = "".join(f"    var b{k} := x + {k}\n" for k in range(1, n_b + 1))
    ret = " + ".join(f"(b{k} - b{k})" for k in range(1, n_b + 1))
    return vectors().replace("fn v(", "fn one(") + f"""fn top(out: 256 bytes, inp: 256 bytes, x: u64) -> u64
    requires disjoint(out, inp, 1), x <= 10
    ensures out = bytes_of(idw(words(inp)))
    returns x
    trace depends on x
{{
{decl}    one(out, inp)
    return x + {ret}
}}
"""


def across_a_call(n):
    """Five parameters, `n` variables and a loop's counter, all alive across a call of a function that writes every
    register a called function may."""
    wide = "".join(f"    var w{k} := x + {k}\n" for k in range(1, 12))
    back = " + ".join(f"(w{k} - w{k})" for k in range(1, 12))
    decl = "".join(f"    var q{k} := p1 + {k}\n" for k in range(1, n + 1))
    ret = "".join(f" + (q{k} - q{k})" for k in range(1, n + 1))
    return f"""fn wide(x: u64) -> u64
    requires x <= 100
    returns x + 1
    trace depends on x
{{
{wide}    return x + 1 + {back}
}}
fn h(p1: u64, p2: u64, p3: u64, p4: u64, p5: u64) -> u64
    requires p1 <= 9, p2 <= 9, p3 <= 4, p4 <= 9, p5 <= 9
    returns p1 + p2 + p4 + p5
    trace depends on p3
{{
{decl}    for i in 0..p3 {{
        let t := wide(i)
    }}
    return p1 + p2 + p4 + p5{ret}
}}
"""


def most(make, arch, entry, top=40):
    """The largest `n` for which `make(n)` is lowered, and what the compiler says of the next."""
    n = next(k for k in range(top) if said(make(k + 1), arch, entry) is not None)
    assert all(said(make(k), arch, entry) is None for k in range(1 if make is not across_a_call else 0, n + 1))
    return n, said(make(n + 1), arch, entry)


def two(first_body, second_body, second_calls_first=False):
    """Two functions of one source: `one(x)` and `top(x)`."""
    call = "    let c := one(x)\n" if second_calls_first else ""
    back = " + (c - c)" if second_calls_first else ""
    return f"""fn one(x: u64) -> u64
    requires x <= 10
    returns x
    trace depends on x
{{
{first_body.replace("BACK", "")}}}
fn top(x: u64) -> u64
    requires x <= 10
    returns x
    trace depends on x
{{
{call}{second_body.replace("BACK", back)}}}
"""


def one_machine(text, fn, arch=X86):
    """The source with the body of the function `fn` written for one machine (`for MACHINE {`)."""
    head, sep, rest = text.partition(f"fn {fn}(")
    now = rest.replace("\n{\n", f"\nfor {arch} {{\n", 1)
    assert sep and now != rest, fn
    return head + sep + now


def refusals(report):
    """The refusals of a report, each function's own text: the first, and those that follow `also, in fn`."""
    return sorted(re.split(r"\n\nalso, in fn `\w+`:\n", report))


RECURSION = """fn down(n: u64) -> u64
    requires n <= 10
    returns 0
    trace depends on n
{
    if n == 0 { return 0 }
    return down(n - 1)
}
"""


def body(n, name="a", extra=""):
    decl = "".join(f"    var {name}{k} := x + {k}\n" for k in range(1, n + 1))
    ret = " + ".join(f"({name}{k} - {name}{k})" for k in range(1, n + 1))
    return f"{decl}{extra}    return x + {ret}BACK\n"


class NoRegister(unittest.TestCase):
    maxDiff = None

    def the_report(self, text, entry, arch=X86):
        report = said(text, arch, entry)
        self.assertIsNotNone(report, "the source was lowered")
        self.assertIn(NO_REGISTER, report)
        self.assertNotIn("__inl_", report)
        self.assertNotIn("__call_", report)
        return report

    def test_01_every_one_is_said_at_once_and_what_it_says_fits(self):
        text = sixteen()
        self.assertIsNone(said(text, "arm64", "f"), "AArch64 has registers for them all")
        report = self.the_report(text, "f")
        self.assertIn("line 17: `var a12: u64` has no free register in fn `f` on x86_64 (all 12 eligible registers are occupied", report)
        declarations = recipes(report).get("f")
        self.assertIsNotNone(declarations, report)
        # sixteen variables and the parameter, all alive at the `return`
        self.assertEqual(len(declarations), 16 + 1 - X86_REGISTERS, report)
        self.assertEqual(len({d[3] for d in declarations}), len(declarations))
        for line, arch, role, name in declarations:
            self.assertEqual((arch, role), (X86, "var"))
            self.assertEqual(text.split("\n")[line - 1].strip(), f"var {name} := x + {name[1:]}")
        fits = moved(text, declarations)
        self.assertIsNone(said(fits, X86, "f"))
        self.assertIsNone(said(fits, "arm64", "f"))
        for arch in (X86, "arm64"):
            shown(self, fits, arch, "f")
        # no more than are needed: with any one of them left in a register, a variable is without one again
        for k in range(len(declarations)):
            again = said(moved(text, declarations[:k] + declarations[k + 1:]), X86, "f")
            self.assertIsNotNone(again, declarations[k])
            self.assertIn(NO_REGISTER, again)
            self.assertEqual(len(recipes(again)["f"]), 1, again)
        # what the report says to write is what it gives, and it names no other declaration
        self.assertIn("    - write `stack(x86_64) ` before each of them", report)
        named = set(re.findall(r"`stack\(x86_64\) (?:let|var) (\w+)", report))
        self.assertEqual(named, {d[3] for d in declarations}, report)
        # one that fits is lowered as it was: nothing is said, and nothing is on the stack that was not written so
        self.assertIsNone(said(sixteen(n=11), X86, "f"))
        # a declaration that is on the stack already is not among those given
        already = text.replace("    var a1 := ", "    stack(x86_64) var a1 := ")
        fewer = recipes(self.the_report(already, "f"))["f"]
        self.assertEqual(len(fewer), len(declarations) - 1)
        self.assertNotIn("a1", {d[3] for d in fewer})
        self.assertIsNone(said(moved(already, fewer), X86, "f"))
        # the record of the refused function has the source's lines, not what it was lowered to with them moved
        parsed = ode_unified.parse_unified(text, "t.ode", c_abi_fn="f")
        record = parsed["fns"][0]["impls"][X86]
        self.assertEqual(record["hl_err"], report)
        self.assertEqual(record["lines"], [line[4:] for line in text.split("\n")[5:-2]])
        self.assertNotIn("hl_meta", record)
        self.assertEqual(record["extra_clauses"], [])
        self.assertIn("hl_meta", parsed["fns"][0]["impls"]["arm64"])

    def test_02_the_counter_of_a_for_is_called_that_and_is_not_moved(self):
        text = counted()
        report = self.the_report(text, "g")
        self.assertIn("line 16: the counter of `for i` has no free register in fn `g` on x86_64", report)
        self.assertNotIn("`var i", report)
        declarations = recipes(report)["g"]
        self.assertEqual(len(declarations), 1, report)
        self.assertNotEqual(declarations[0][3], "i")
        fits = moved(text, declarations)
        self.assertIsNone(said(fits, X86, "g"))
        for arch in (X86, "arm64"):
            shown(self, fits, arch, "g")
        # in a branch
        report = self.the_report(COUNTER_IN_A_BRANCH, "g")
        self.assertIn(f"line {at(COUNTER_IN_A_BRANCH, 'for i in 0..n')}: the counter of `for i` has no free register in fn `g`", report)
        self.assertNotIn("i", {d[3] for d in recipes(report)["g"]})
        self.assertIsNone(said(moved(COUNTER_IN_A_BRANCH, recipes(report)["g"]), X86, "g"))
        # (a counter cannot be declared on the stack before its loop either: the `for` has its own)
        before = text.replace("    for i in 0..n\n", "    stack var i := 0\n    for i in 0..n\n")
        self.assertIn("the counter of `for i` has no free register", said(before, X86, "g"))
        # alive with the variable that has no register, it is not marked as one that can be moved
        report = self.the_report(COUNTER_ALIVE, "g")
        self.assertRegex(report, r"(?m)^    i = \w+ \[(?:[^\]]*; )?counter of a `for`\]$")
        self.assertNotRegex(report, r"(?m)^    i = .*safe for stack var")
        declarations = recipes(report)["g"]
        self.assertNotIn("i", {d[3] for d in declarations})
        fits = moved(COUNTER_ALIVE, declarations)
        self.assertIsNone(said(fits, X86, "g"))
        shown(self, fits, X86, "g")

    def test_03_a_local_of_an_inline_fn_is_not_moved_another_is(self):
        report = self.the_report(INLINE_LOCAL, "f")
        self.assertIn("`let t: u64` (from inline fn) has no free register in fn `f` on x86_64", report)
        declarations = recipes(report)["f"]
        self.assertEqual(len(declarations), 1, report)
        self.assertNotEqual(declarations[0][3], "t")
        self.assertRegex(INLINE_LOCAL.split("\n")[declarations[0][0] - 1], rf"^    var {declarations[0][3]}\b")
        fits = moved(INLINE_LOCAL, declarations)
        self.assertIsNone(said(fits, X86, "f"))
        shown(self, fits, X86, "f")
        # also where it is the least used of what is alive
        report = self.the_report(INLINE_LOCAL_LEAST_USED, "f")
        declarations = recipes(report)["f"]
        self.assertEqual(len(declarations), 1, report)
        self.assertNotEqual(declarations[0][3], "t")
        self.assertIsNone(said(moved(INLINE_LOCAL_LEAST_USED, declarations), X86, "f"))

    def test_04_where_nothing_can_be_moved_that_is_said(self):
        report = self.the_report(ALL_PARAMETERS, "h")
        self.assertIn("the counter of `for i` has no free register in fn `h` on x86_64 (all 6 eligible registers are occupied", report)
        self.assertEqual(recipes(report), {}, report)
        self.assertIn("  no variable of fn `h` can be moved to the stack to make room for it", report)
        for p in ("p1", "p2", "p3", "p4", "p5", "p6"):
            self.assertRegex(report, rf"(?m)^    {p} = \w+ \[across call: leaf; cold param: copy to stack var to free reg\]$")
        # what it says of a number parameter can be done, and is `shown`
        self.assertIn("    - or copy a parameter to a stack var to free its register: `stack(x86_64) var saved_p1: u64 := p1` (then use `saved_p1`)", report)
        done = ALL_PARAMETERS.replace("{\n    for i in 0..p3 {", "{\n    stack(x86_64) var saved_p1: u64 := p1\n    for i in 0..p3 {")
        done = done.replace("    return p1 + p2", "    return saved_p1 + p2")
        self.assertNotEqual(done, ALL_PARAMETERS)
        self.assertIsNone(said(done, X86, "h"))
        shown(self, done, X86, "h")
        shown(self, ALL_PARAMETERS, "arm64", "h")
        # a run of bytes: a stack variable cannot be indexed, so it is not offered for the stack
        report = self.the_report(A_BUFFER, "h")
        self.assertRegex(report, r"(?m)^    buf = \w+ \[across call: leaf; buffer parameter\]$")
        self.assertRegex(report, r"(?m)^    n = \w+ \[across call: leaf; cold param: copy to stack var to free reg\]$")
        self.assertNotIn("saved_buf", report)
        self.assertIn("`stack(x86_64) var saved_n: u64 := n` (then use `saved_n`)", report)
        copied = A_BUFFER.replace("{\n    for i in 0..p3 {", "{\n    stack(x86_64) var saved: u64 := buf\n    for i in 0..p3 {").replace("    return buf[0]", "    return saved[0]")
        self.assertIn("cannot index `stack var` `saved` directly as a pointer", said(copied, X86, "h"))
        # the same where it is a parameter that has no register
        report = said(A_PARAMETER, X86, "top")
        self.assertIn("parameters `p5` (in `r8`), `p6` (in `r9`) are live across call(s) (leaf) in fn `big` on x86_64, "
                      "which clobber those registers, and no free call-preserved registers remain", report)
        self.assertRegex(report, r"(?m)^    a = \w+(?: \(from \w+\))? \[buffer parameter\]$")
        self.assertRegex(report, r"(?m)^    n = \w+(?: \(from \w+\))? \[cold param: copy to stack var to free reg\]$")
        self.assertNotIn("saved_a", report)
        self.assertIn("    - copy a cold parameter (not in proof clauses) into an explicit stack slot before the call: "
                      "`stack(x86_64) var saved_p5: u64 := p5`\n"
                      "    - copy a cold parameter (not in proof clauses) into an explicit stack slot before the call: "
                      "`stack(x86_64) var saved_p6: u64 := p6`\n"
                      "    - or pass fewer parameters across the call", report)
        # eight runs of bytes: no copy to the stack is spoken of
        report = said(EIGHT_RUNS, X86, "top")
        self.assertIn("parameters `b5` (in `r8`), `b6` (in `r9`) are live across call(s) (leaf) in fn `big` on x86_64", report)
        self.assertEqual(len(re.findall(r"(?m)^    b\d = \w+(?: \(from \w+\))? \[buffer parameter\]$", report)), 6, report)
        self.assertTrue(report.endswith("  how to fix:\n    - pass fewer parameters across the call / split into a smaller helper `fn`"), report)
        self.assertNotIn("stack", report.split("how to fix:")[1])
        # six runs of bytes and a loop's counter: nothing can be moved, and no stack is spoken of
        report = self.the_report(SIX_RUNS, "h")
        self.assertEqual(recipes(report), {})
        self.assertEqual(len(re.findall(r"(?m)^    b\d = \w+ \[across call: leaf; buffer parameter\]$", report)), 6, report)
        self.assertIn("  no variable of fn `h` can be moved to the stack to make room for it\n  how to fix:\n", report)
        self.assertIn("    - note: none of the live locals above can become a `stack var`; factor the call or shorten live ranges across the call", report)
        self.assertNotIn("stack(", report)
        # six runs of bytes and a variable of the function's own: that one is moved
        report = self.the_report(SIX_RUNS_AND_ONE, "h")
        self.assertEqual([d[3] for d in recipes(report)["h"]], ["j"], report)
        self.assertIsNone(said(moved(SIX_RUNS_AND_ONE, recipes(report)["h"]), X86, "h"))
        # where the variable without a register is itself the one thing of the function that can be moved, it is
        report = self.the_report(ONLY_ITSELF, "h")
        self.assertEqual([d[3] for d in recipes(report)["h"]], ["j"], report)
        fits = moved(ONLY_ITSELF, recipes(report)["h"])
        self.assertIsNone(said(fits, X86, "h"))
        shown(self, fits, X86, "h")

    def test_05_where_the_stack_has_no_room_that_is_said_at_once(self):
        # five on the stack (40 bytes) and the six registers the function saves (48)
        need = 8 * (16 + 1 - X86_REGISTERS) + 8 * 6
        short = sixteen(stack=f"    stack {need - 8}\n")
        report = self.the_report(short, "f")
        self.assertEqual(recipes(report), {}, report)
        self.assertIn(f"  5 variables of fn `f` have no register, and its stack has no room for that many: with the 5 least used on "
                      f"the stack (lines 7, 8, 9, 10, 11) it needs {need} bytes, and its contract says `stack {need - 8}`", report)
        self.assertNotIn("write `stack(x86_64) ` before", report)
        self.assertIn("    - narrow an earlier `let` lifetime", report)
        # with room for them the declarations are given, and written so the source is `shown`
        enough = sixteen(stack=f"    stack {need}\n")
        report = self.the_report(enough, "f")
        declarations = recipes(report)["f"]
        self.assertEqual(len(declarations), 5)
        fits = moved(enough, declarations)
        self.assertIsNone(said(fits, X86, "f"))
        shown(self, fits, X86, "f")
        # the search for the declarations has an end: where it is reached, that is said and none are given
        most = ode_hl.MOST_MOVED
        self.assertGreaterEqual(most, 64)
        try:
            ode_hl.MOST_MOVED = 3
            report = self.the_report(sixteen(), "f")
        finally:
            ode_hl.MOST_MOVED = most
        self.assertEqual(recipes(report), {}, report)
        self.assertIn("  with 3 declarations on the stack there are still variables of fn `f` without a register: it has to hold "
                      "fewer values at a time\n  how to fix:\n    - narrow an earlier `let` lifetime", report)
        self.assertNotIn("stack(", report)

    def test_06_a_refusal_behind_the_registers_is_said_with_them(self):
        text = sixteen(extra="    let p := a1 * a2\n")
        report = self.the_report(text, "f")
        self.assertIn("line 17: `var a12: u64` has no free register", report)
        declarations = recipes(report)["f"]
        self.assertEqual(len(declarations), 17 + 1 - X86_REGISTERS, report)
        self.assertIn("  with them there, the compiler stops at:\n    t.ode: line 22: scalar `*` takes a constant factor", report)
        # so it is: written so, that is what the compiler says, and nothing of registers
        then = said(moved(text, declarations), X86, "f")
        self.assertTrue(then.startswith("t.ode: line 22: scalar `*` takes a constant factor"), then)
        self.assertNotIn(NO_REGISTER, then)
        # the same for a refusal that is made after the function is lowered: one that calls itself and does not
        # say what gets less (the sixteen are alive across that call, which keeps six registers)
        text = sixteen().replace("    return x + ", "    if x == 0 { return x }\n    return f(x - 1) + 1 + ")
        report = self.the_report(text, "f")
        self.assertEqual(len(recipes(report)["f"]), 16 - 6, report)
        self.assertIn(f"  with them there, the compiler stops at:\n    t.ode: line {at(text, 'return f(x - 1)')}: recursive fn `f` calls itself "
                      f"without a `decreases <param>` clause", report)

    def test_07_the_least_used_are_taken(self):
        report = self.the_report(LEAST_USED, "f")
        self.assertIn("line 16: `var acc: u64` has no free register", report)
        declarations = recipes(report)["f"]
        self.assertEqual(len(declarations), 2, report)
        for line, arch, role, name in declarations:
            self.assertRegex(name, r"^c\d+$", "a variable used once at the end, not the one the loop writes")
        fits = moved(LEAST_USED, declarations)
        self.assertIsNone(said(fits, X86, "f"))
        shown(self, fits, X86, "f")
        # a statement in a loop counts for more than one outside: the variable only the loop uses stays
        report = self.the_report(ONLY_IN_A_LOOP, "f")
        declarations = recipes(report)["f"]
        self.assertEqual(len(declarations), 3, report)
        self.assertNotIn("acc", {d[3] for d in declarations})
        fits = moved(ONLY_IN_A_LOOP, declarations)
        self.assertIsNone(said(fits, X86, "f"))
        shown(self, fits, X86, "f")

    def test_08_vectors(self):
        text = vectors()
        self.assertIsNone(said(text, "arm64", "v"))
        report = self.the_report(text, "v")
        self.assertIn("`let v15: u32x4` has no free register in fn `v` on x86_64 (all 14 eligible registers are occupied", report)
        declarations = recipes(report)["v"]
        self.assertEqual(len(declarations), 16 - X86_VECTORS, report)
        for line, arch, role, name in declarations:
            self.assertEqual(role, "let")
            self.assertRegex(text.split("\n")[line - 1], rf"^    let {name}: u32x4 := ")
        fits = moved(text, declarations)
        self.assertIsNone(said(fits, X86, "v"))
        for arch in (X86, "arm64"):
            shown(self, fits, arch, "v")

    def test_09_every_function_is_said_at_once(self):
        # two functions, each with a refusal of its own
        text = two(body(13), body(9, "b", extra="    let p := b1 * b2\n"))
        report = said(text, X86, "top")
        self.assertTrue(report.startswith(f"t.ode: line {at(text, 'var a12 ')}: `var a12: u64` has no free register in fn `one`"), report)
        self.assertIn(f"\n\nalso, in fn `top`:\nt.ode: line {at(text, 'let p := b1 * b2')}: scalar `*` takes a constant factor", report)
        self.assertEqual(list(recipes(report)), ["one"])
        # one refusal: no word of another function
        for alone in (two(body(13), body(3, "b")), two(body(3), body(9, "b", extra="    let p := b1 * b2\n"))):
            report = said(alone, X86, "top")
            self.assertIsNotNone(report)
            self.assertNotIn("also, in fn", report)
        self.assertIsNone(said(two(body(3), body(3, "b")), X86, "top"))

        # the caller is lowered against what the function it calls will be: both sets are given, and with both
        # written the source is lowered and `shown`
        text = two(body(14), body(13, "b"), second_calls_first=True)
        report = said(text, X86, "top")
        both = recipes(report)
        self.assertEqual(sorted(both), ["one", "top"], report)
        self.assertNotIn("was worked out without", report)
        fits = moved(text, both["one"] + both["top"])
        self.assertIsNone(said(fits, X86, "top"), said(fits, X86, "top"))
        shown(self, fits, X86, "top")
        # with the called function's declarations alone, the caller's set is the one that was given
        half = moved(text, both["one"])
        self.assertEqual(recipes(said(half, X86, "top")), {"top": both["top"]})

        # a caller that fits against what the called function will be is not reported: `one` keeps the registers
        # it does not write, and it writes few once its two vectors are on the stack (taken to change every
        # register, it would leave `top` six for the ten values alive across the call)
        text = vector_callee()
        report = said(text, X86, "top")
        self.assertEqual(sorted(recipes(report)), ["one"], report)
        self.assertNotIn("also, in fn", report)
        fits = moved(text, recipes(report)["one"])
        self.assertIsNone(said(fits, X86, "top"))
        shown(self, fits, X86, "top")

        # where the called function does not compile at all, the caller's registers are worked out without it
        text = two(body(3, extra="    let p := a1 * a2\n"), body(13, "b"), second_calls_first=True)
        report = said(text, X86, "top")
        self.assertTrue(report.startswith(f"t.ode: line {at(text, 'let p := a1 * a2')}: scalar `*` takes a constant factor"), report)
        self.assertIn("\n\nalso, in fn `top`:\n", report)
        self.assertIn("  (this was worked out without `one`, which does not compile yet: it may change once `one` does)", report)

        # a function of another file: its refusal is not mixed with the source's own
        with tempfile.TemporaryDirectory(prefix="ode_noreg_") as store:
            lib = os.path.join(store, "lib.ode")
            with open(lib, "w", encoding="utf-8") as f:
                f.write("fn good(x: u64) -> u64\n    requires x <= 10\n    returns x\n    trace depends on x\n{\n    return x\n}\n"
                        + sixteen().replace("fn f(", "fn wide("))
            text = f'use lib = "{ode_unified.module_hash_file(lib)}"\n' + two(body(3, extra="    let p := a1 * a2\n"), body(13, "b"))
            parsed = ode_unified.parse_unified(text, "t.ode", c_abi_fn="top", stores=(store,))
        said_of = {f["name"].split("__")[-1]: f["impls"][X86].get("hl_err") for f in parsed["fns"]}
        self.assertEqual(sorted(k for k, v in said_of.items() if v), ["one", "top", "wide"])
        self.assertNotIn("also, in fn", said_of["wide"])
        self.assertEqual(said_of["one"].count("also, in fn"), 1)
        self.assertIn("\n\nalso, in fn `top`:\n", said_of["one"])
        self.assertEqual(said_of["top"].count("also, in fn"), 1)
        self.assertIn("\n\nalso, in fn `one`:\n", said_of["top"])

    def test_10_random_functions(self):
        """What a report says to do can be done, and then no variable is without a register."""
        told = 0
        for seed in range(N_SEEDS):
            rng = random.Random(20261130 + seed)
            n = rng.randrange(8, 22)
            names = [f"q{k}" for k in range(n)]
            lines, alive = [], ["x"]
            for k, name in enumerate(names):
                src = rng.choice(alive)
                lines.append(f"    {rng.choice(['let', 'var'])} {name} := {src} + {k + 1}")
                alive.append(name)
                if rng.random() < 0.25 and k >= 2:
                    # a loop that reads some of what is alive
                    read = rng.sample(alive[1:], min(len(alive) - 1, rng.randrange(1, 4)))
                    lines.append(f"    for i{k} in 0..n {{")
                    lines.append("        let w := " + " + ".join(f"({r} - {r})" for r in read))
                    lines.append("    }")
            kept = rng.sample(names, rng.randrange(1, n + 1))
            ret = " + ".join(f"({v} - {v})" for v in kept)
            text = "fn f(n: u64, x: u64) -> u64\n    requires n <= 4, x <= 10\n    returns x\n    trace depends on n\n{\n" + "\n".join(lines) + f"\n    return x + {ret}\n}}\n"
            report = said(text, X86, "f")
            if report is None:
                continue
            self.assertIn(NO_REGISTER, report, f"seed {seed}")
            declarations = recipes(report).get("f")
            self.assertIsNotNone(declarations, f"seed {seed}: every variable here is a plain declaration\n{report}")
            told += 1
            for line, arch, role, name in declarations:
                self.assertRegex(text.split("\n")[line - 1], rf"^ +{role} {name} := ", f"seed {seed}")
            self.assertIsNone(said(moved(text, declarations), X86, "f"), f"seed {seed}\n{text}\n{report}")
        self.assertGreaterEqual(told, N_SEEDS // 4, "too few of the random functions were without a register")

    def test_11_two_declarations_of_one_name(self):
        first, second = at(TWO_OF_ONE_NAME, "var t := x + 1"), at(TWO_OF_ONE_NAME, "var t := x + 2")
        report = self.the_report(TWO_OF_ONE_NAME, "f")
        self.assertIn(f"line {first}: `var t: u64` has no free register", report)
        declarations = recipes(report)["f"]
        self.assertEqual(declarations, [(first, X86, "var", "t"), (second, X86, "var", "t")], report)
        fits = moved(TWO_OF_ONE_NAME, declarations)
        self.assertIsNone(said(fits, X86, "f"))
        shown(self, fits, X86, "f")
        # each alone leaves the other without a register
        for one, other in ((declarations[0], second), (declarations[1], first)):
            again = said(moved(TWO_OF_ONE_NAME, [one]), X86, "f")
            self.assertIn(f"line {other}: `var t: u64` has no free register", again)
            self.assertEqual(recipes(again)["f"], [(other, X86, "var", "t")])
        # in two blocks
        first, second = at(TWO_BLOCKS, "var t := x + 1"), at(TWO_BLOCKS, "var t := x + 2")
        declarations = recipes(self.the_report(TWO_BLOCKS, "f"))["f"]
        self.assertEqual(declarations, [(first, X86, "var", "t"), (second, X86, "var", "t")])
        fits = moved(TWO_BLOCKS, declarations)
        self.assertIsNone(said(fits, X86, "f"))
        shown(self, fits, X86, "f")

    def test_12_a_body_for_one_machine(self):
        both = sixteen()
        one = both.replace("\n{\n", "\nfor x86_64 {\n", 1)
        self.assertNotEqual(one, both)
        report = self.the_report(one, "f")
        self.assertEqual(report, said(both, X86, "f"))
        fits = moved(one, recipes(report)["f"])
        self.assertIsNone(said(fits, X86, "f"))
        shown(self, fits, X86, "f")

    def test_13_the_numbers_said_are_the_numbers_found(self):
        found = {}
        for arch in (X86, "arm64"):
            # scalars alive at once: the variables of `sixteen` and its parameter
            n, then = most(lambda k: sixteen(n=k), arch, "f")
            self.assertIn(f"on {arch} (all {n + 1} eligible registers are occupied", then)
            # of them kept across any call: five parameters, the variables, and the loop's counter
            q, then = most(across_a_call, arch, "h")
            self.assertIn(f"the counter of `for i` has no free register in fn `h` on {arch} (all {5 + q + 1} eligible registers are occupied", then)
            # vectors of four lanes
            v, then = most(vectors, arch, "v")
            self.assertIn(f"on {arch} (all {v} eligible registers are occupied", then)
            found[arch] = (n + 1, 5 + q + 1, v)
        self.assertEqual(found, {X86: (X86_REGISTERS, 6, X86_VECTORS), "arm64": (22, 10, 22)})
        (xs, xk, xv), (as_, ak, av) = found[X86], found["arm64"]
        self.assertIn(f"`x86_64` has fewer registers for variables ({xs} scalars, {xk} of them kept across any call; {xv} `xmm`) than `arm64` "
                      f"({as_} scalars, {ak} kept across any call; {av} NEON)", said(sixteen(), X86, "f"))
        for path, sentence in (
            ("docs/QUICKSTART.md", f"Registers: `x86_64` {xs} scalar ({xk} kept across a call), {xv} `u32x4`; `arm64` {as_} ({ak}), {av}. "
                                   f"More is refused, with the declarations to write `stack` before."),
            ("paper/quickstart.typ", f"Registers for variables: `x86_64` {xs} scalar ({xk} kept across a call), {xv} `u32x4`; `arm64` {as_} ({ak}), {av}. "
                                     f"More is refused, with the declarations to write `stack` before."),
            ("paper/HIGH-LEVEL-ODE-SPEC.md", f"(`x86_64`: {xs} scalars, {xk} of them kept across any call, and {xv} `u32x4`; `arm64`: {as_}, {ak} and {av}), it refuses."),
        ):
            with open(os.path.join(ROOT, path), encoding="utf-8") as f:
                self.assertIn(sentence, f.read(), path)
        with open(os.path.join(ROOT, "paper/HIGH-LEVEL-ODE-SPEC.md"), encoding="utf-8") as f:
            self.assertNotIn("does the compiler spill", f.read())

    def test_14_a_body_for_one_machine_comes_with_the_other_functions(self):
        times = "scalar `*` takes a constant factor"
        # a function without a register for a variable and one with a `*` of two values; the functions that call
        # each other with a set of declarations each; a recursion without `decreases` and a function without a
        # register: (the source, the functions whose bodies are written for one machine, how many refusals)
        mixed = two(body(13), body(9, "b", extra="    let p := b1 * b2\n"))
        calls = two(body(14), body(13, "b"), second_calls_first=True)
        recursion = RECURSION + two(body(13), body(3, "b"))
        for text, fns, n in ((mixed, ("top",), 2), (mixed, ("one",), 2), (mixed, ("one", "top"), 2),
                             (calls, ("top",), 2), (calls, ("one", "top"), 2), (recursion, ("down",), 2)):
            both = said(text, X86, "top")
            self.assertEqual(len(refusals(both)), n, both)
            one = text
            for fn in fns:
                one = one_machine(one, fn)
            report = said(one, X86, "top")
            self.assertEqual(refusals(report), refusals(both), fns)
            self.assertEqual(recipes(report), recipes(both), fns)
        # the function whose refusal is raised says its own first; of two, the one that is lowered first
        report = said(one_machine(one_machine(mixed, "top"), "one"), X86, "top")
        self.assertTrue(report.startswith(f"t.ode: line {at(mixed, 'var a12 ')}: `var a12: u64` has no free register in fn `one`"), report)
        self.assertIn(f"\n\nalso, in fn `top`:\nt.ode: line {at(mixed, 'let p := b1 * b2')}: {times}", report)
        report = said(one_machine(mixed, "top"), X86, "top")
        self.assertTrue(report.startswith(f"t.ode: line {at(mixed, 'let p := b1 * b2')}: {times}"), report)
        self.assertIn(f"\n\nalso, in fn `one`:\nt.ode: line {at(mixed, 'var a12 ')}: `var a12: u64` has no free register in fn `one`", report)
        report = said(one_machine(recursion, "down"), X86, "top")
        self.assertTrue(report.startswith("t.ode: line 7: recursive fn `down` calls itself without a `decreases <param>` clause"), report)
        self.assertIn("\n\nalso, in fn `one`:\n", report)
        # both sets of declarations are given, and with both written the source is lowered and `shown`
        text = one_machine(calls, "top")
        sets = recipes(said(text, X86, "top"))
        self.assertEqual(sorted(sets), ["one", "top"])
        fits = moved(text, sets["one"] + sets["top"])
        self.assertIsNone(said(fits, X86, "top"))
        shown(self, fits, X86, "top")
        # one refusal: no word of another function
        alone = one_machine(two(body(3), body(9, "b", extra="    let p := b1 * b2\n")), "top")
        report = said(alone, X86, "top")
        self.assertIn(times, report)
        self.assertNotIn("also, in fn", report)
        self.assertIsNone(said(one_machine(two(body(3), body(3, "b")), "top"), X86, "top"))
        # a function with a body for each machine: the refusal of the other machine's body is still said
        ending = "    return x + (b1 - b1) + (b2 - b2) + (b3 - b3)\n}\n"
        text = one_machine(two(body(3), body(3, "b")), "top")
        self.assertTrue(text.endswith(ending))
        text += "for arm64 {\n    let p := x * x\n    return x\n}\n"
        for arch in (X86, "arm64"):
            self.assertIn(f"t.ode: line {at(text, 'let p := x * x')}: {times}", said(text, arch, "top"), arch)


if __name__ == "__main__":
    unittest.main()
