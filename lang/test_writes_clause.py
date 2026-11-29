"""The `writes` clause of a loop: `writes out[.. j] = f(args)` (count up) and `writes out[j ..] = f(args)`
(count down).

What follows `=` names a list by the use of a definition. A slice of that list or its place `i` written
after it (`f(args)[.. j]`, `f(args)[j ..]`, `f(args)[i]`) says nothing more and is dropped where the clause
is read, before any name in it is replaced: by a register, by the number an `unroll` puts for it. What is
tested, on x86-64 and AArch64:

- each such form is `shown` by the verifier in Lean (`odeverify`) and the one in Rust (`ode-verify2`),
  whatever the loop's variables are called, and lowers to exactly what the plain form lowers to;
- the place that is given out says the plain form;
- the clause still binds: a loop body or a bound that does not fit it is refused;
- what is no use of a definition (another index after it, a list written out in place) is refused for that,
  and so is a definition that is not one list made from 0 on; in both cases doing what the hint says
  gives a source that is shown;
- on Linux x86-64 the compiled code is run, and what it writes compared with bytes computed here.
"""
import os
import platform
import random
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
    for i in 0..1 unroll {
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


# (name, the source with the plain clause, the same source with something after the use of the definition)
SAME = [
    ("a slice, the loop counts in i", up("i", "inc_bytes(src)"), up("i", "inc_bytes(src)[.. i]")),
    ("the place i, the loop counts in i", up("i", "inc_bytes(src)"), up("i", "inc_bytes(src)[i]")),
    ("a slice, the loop counts in g", up("g", "inc_bytes(src)"), up("g", "inc_bytes(src)[.. g]")),
    ("the place i, the loop counts in g", up("g", "inc_bytes(src)"), up("g", "inc_bytes(src)[i]")),
    ("the place i, inside `for i ... unroll`", UNROLL.replace("RHS", "inc_bytes(src)"), UNROLL.replace("RHS", "inc_bytes(src)[i]")),
    ("a slice, inside `for i ... unroll`", UNROLL.replace("RHS", "inc_bytes(src)"), UNROLL.replace("RHS", "inc_bytes(src)[.. g]")),
    ("counting down, a slice", DOWN.replace("RHS", "inc_bytes(src)"), DOWN.replace("RHS", "inc_bytes(src)[j ..]")),
    ("counting down, the place i", DOWN.replace("RHS", "inc_bytes(src)"), DOWN.replace("RHS", "inc_bytes(src)[i]")),
]


def lowered(text):
    parsed = ode_unified.parse_unified(text, src="<writes>", c_abi_fn="inc_copy")
    return {im["arch"]: tuple(im["lines"]) for f in parsed["fns"] for im in f["impls"].values()}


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

    def test_01_what_is_dropped_where_the_clause_is_read(self):
        for said, want in [
            ("f(src)", "f(src)"),
            ("f(src)[i]", "f(src)"),
            ("f(src)[.. j]", "f(src)"),
            ("f(src)[.. 3 * g]", "f(src)"),
            ("f(src)[j ..]", "f(src)"),
            ("f(src)[4 * g + 1 ..]", "f(src)"),
            ("m.f(src, n)[ i ]", "m.f(src, n)"),
            ("f(a[0], b[i])[.. n[1]]", "f(a[0], b[i])"),                 # brackets inside the slice and inside the arguments
            ("f(src)[g]", "f(src)[g]"),                                  # another name: kept, and refused later
            ("f(src)[3 * g]", "f(src)[3 * g]"),
            ("f(src)[i + 1]", "f(src)[i + 1]"),
            ("f(src)[i][i]", "f(src)[i]"),                               # one, not two
            ("f(g[i])", "f(g[i])"),                                      # an index inside the arguments is no place of the list
            ("[ src[k] for k in 0..4 ]", "[ src[k] for k in 0..4 ]"),
            ("[i]", "[i]"),                                              # nothing before it
            ("f(src)]", "f(src)]"),                                      # a bracket with none to open it: left as it is
        ]:
            self.assertEqual(hl_ast.written_list(said), want, said)

    def test_02_each_form_is_shown_and_lowers_to_what_the_plain_form_lowers_to(self):
        for k, (name, plain, other) in enumerate(SAME):
            self.assertNotEqual(plain, other, name)
            want = lowered(plain)
            self.assertEqual(sorted(want), sorted(ARCHES), name)
            with self.subTest(name, lowers="the same"):
                self.assertEqual(lowered(other), want)
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    _, res = self.pack(other, arch, f"same_{k}")
                    self.assertEqual(res["verdict"], "shown", f"{name} ({arch}): {res}")
                    for v in VERIFIERS:
                        self.assertTrue(res["verifiers"][v]["ok"], f"{name} ({arch}): {v}")

    def test_03_the_plain_forms_are_shown(self):
        # (They were before; if these fail, test_02 says nothing about the other forms.)
        for k, text in enumerate([up("i", "inc_bytes(src)"), up("g", "inc_bytes(src)"), UNROLL.replace("RHS", "inc_bytes(src)"),
                                  DOWN.replace("RHS", "inc_bytes(src)")]):
            for arch in ARCHES:
                with self.subTest(k, arch=arch):
                    _, res = self.pack(text, arch, f"plain_{k}")
                    self.assertEqual(res["verdict"], "shown", f"{k} ({arch}): {res}")

    def test_04_the_place_given_out_says_the_plain_form(self):
        for name, _, other in SAME:
            for arch, lines in lowered(other).items():
                wrote = [l.strip() for l in lines if l.strip().startswith("wrote ")]
                self.assertEqual(len(wrote), 1, f"{name} ({arch}): {wrote}")
                if "counting down" in name:
                    self.assertRegex(wrote[0], r"^wrote out\[[a-z0-9]+ \.\.\] = inc_bytes\(src\)$", f"{name} ({arch})")
                else:
                    self.assertRegex(wrote[0], r"^wrote out\[\.\. [a-z0-9]+\] = inc_bytes\(src\)$", f"{name} ({arch})")

    def test_05_the_clause_still_binds(self):
        clause = "writes out[.. i] = inc_bytes(src)[i]"
        good = up("i", "inc_bytes(src)[i]")
        self.assertIn(clause, good)
        other_list = good.replace("def inc_bytes(src) {", "def dec_bytes(src) {\n    [ (src[j] + 255) % 256 for j in 0..64 ]\n}\n\ndef inc_bytes(src) {")
        for name, text, why in [
            # the body writes another byte than the list has: a run of the code shows it
            ("wrong body", good.replace("(b + 1) & 255", "(b + 2) & 255"), "concrete execution disagrees with contract"),
            # the clause says one byte more than is written
            ("one byte more", good.replace(clause, "writes out[.. i + 1] = inc_bytes(src)[i]"), "a byte of the run is not known written"),
            # the clause names another list than the contract
            ("another list", other_list.replace(clause, "writes out[.. i] = dec_bytes(src)[i]"), "need entail"),
            # no clause: what is written is not known at the end
            ("no clause", good.replace("        " + clause + "\n", ""), "a list is expected"),
        ]:
            self.assertNotEqual(text, good, name)
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    reason, _ = self.refusal(text, arch, "binds")
                    self.assertIn(why, reason)

    def test_06_what_is_no_use_of_a_definition_is_refused_for_that_and_the_hint_can_be_followed(self):
        for k, (var, rhs) in enumerate([("g", "inc_bytes(src)[g]"), ("g", "inc_bytes(src)[3 * g]"), ("g", "inc_bytes(src)[j]"),
                                        ("i", "[ (src[j] + 1) % 256 for j in 0..64 ]")]):
            bad = up(var, rhs)
            for arch in ARCHES:
                with self.subTest(rhs, arch=arch):
                    reason, diag = self.refusal(bad, arch, f"not_a_use_{k}")
                    self.assertIn(NOT_A_USE, reason)
                    hint = [l.strip() for l in diag.splitlines() if l.strip().startswith("hint:")]
                    self.assertEqual(len(hint), 1, diag)
                    # the hint says what to write, and names nothing that is refused
                    self.assertIn("`writes out[.. N] = f(args)`", hint[0])
                    self.assertIn("`ensures out = f(args)`", hint[0])
                    self.assertNotIn("for j in", hint[0])
                    # doing what it says: after `=`, what the contract's `ensures out = ...` has after its `=`
                    ensured = [l.split("=", 1)[1].strip() for l in bad.splitlines() if l.strip().startswith("ensures out =")]
                    self.assertEqual(ensured, ["inc_bytes(src)"])
                    fixed = bad.replace(f"writes out[.. {var}] = {rhs}", f"writes out[.. {var}] = {ensured[0]}")
                    self.assertNotEqual(fixed, bad)
                    _, res = self.pack(fixed, arch, f"fixed_{k}")
                    self.assertEqual(res["verdict"], "shown", f"{rhs} ({arch}): {res}")

    def test_08_a_definition_that_is_no_list_from_0_on_is_refused_for_that_and_the_hint_can_be_followed(self):
        one_list = "def inc_bytes(src) {\n    [ (src[j] + 1) % 256 for j in 0..64 ]\n}\n"
        self.assertTrue(up("i", "inc_bytes(src)").startswith(one_list))
        for name, defs in [
            ("calls another one", "def inc2(src) {\n    [ (src[j] + 1) % 256 for j in 0..64 ]\n}\ndef inc_bytes(src) { inc2(src) }\n"),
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

    @unittest.skipUnless(IS_LINUX_X86 and (shutil.which("cc") or shutil.which("gcc")), "runs the x86-64 code on Linux x86-64")
    def test_07_native_bytes_match_bytes_computed_here(self):
        progs = {"up": up("i", "inc_bytes(src)[i]"), "unroll": UNROLL.replace("RHS", "inc_bytes(src)[i]"), "down": DOWN.replace("RHS", "inc_bytes(src)[j ..]")}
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
