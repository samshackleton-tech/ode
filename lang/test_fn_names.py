"""A function is called by its name, whatever else has that name.

A source's own function wins over a built-in operation of the same name. An `inline fn` always did
(`std/vec.ode` has a `const_u32x4` of its own). A regular `fn` named `ext4` or `shl32` did not: the
analysis took a call of it for the built-in operation and the lowering for a call, so its caller called it
with no frame and no stack of its own; and a function named as an x86-64 instruction (`vprord`, `vpaddd`)
gave its callers a `needs avx512` or a `needs avx`. What is tested, on x86-64 and AArch64:

- test_01: for the name of every built-in operation, and for names of instructions and of a register:
  what the compiler gives out for a function of that name and for its caller (instructions, calling
  convention, added clauses, error) is what it gives out when the function has a name of no other use, in
  nine positions of the call;
- test_02: with a name of no other use the callers are `shown` by both verifiers (so what test_01 compares
  with is right), and so are the callers of functions named as built-in operations;
- test_03: where a vector is needed the call is refused, and the refusal says why;
- test_04: an `inline fn` named as a built-in operation is the one used (as it was);
- test_05: a built-in operation stays the built-in where the source has no function of its name, also
  where a file the source uses has one (the names of a file are its own);
- test_06: on Linux x86-64 the compiled callers are run, and their results compared with the bytes here;
- test_07: what a function needs of the processor is read off its instructions and its callees', and
  not off the name of a function or of `data`;
- test_08: where the functions of a source are not known, every name that is no built-in operation's is
  taken for a function's.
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
import ode_hl
import ode_unified

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")

PLAIN = "mine"                                   # a name of no other use
BUILT_INS = tuple(sorted(hl_ast._INTRINSICS))    # the compiler's own list of its built-in operations
# Names of x86-64 instructions that need AVX-512 or AVX, of the family `vpunpck...`, and of a register.
INSTRUCTIONS = ("vpxord", "vmovdqu32", "vpaddd", "vpunpckldq", "vmovq", "zmm3")

CALLEE = """\
fn NAME(buf: n bytes, n: number, i: u64) -> u64
    requires 256 <= n, n <= 4096, i < n
    returns buf[i] below 256
    trace depends on n, i
{
    return buf[i]
}
"""
CALLER_HEAD = """\
fn f(buf: n bytes, n: number, i: u64) -> u64
    requires 256 <= n, n <= 4096, i < n
    returns RETURNS
    trace depends on buf, n, i
{
"""
# position of the call: (what the caller returns, its body, the same in Python)
POSITIONS = {
    "bound, its type written": ("buf[i] + 1", "    let r: u64 := NAME(buf, n, i)\n    return r + 1\n", lambda b, i: b[i] + 1),
    "bound, no type written": ("buf[i] + 1", "    let r := NAME(buf, n, i)\n    return r + 1\n", lambda b, i: b[i] + 1),
    "assigned": ("buf[i]", "    var r: u64 := 0\n    r := NAME(buf, n, i)\n    return r\n", lambda b, i: b[i]),
    "a statement": ("i", "    NAME(buf, n, i)\n    return i\n", lambda b, i: i),
    "the last call": ("buf[i]", "    return NAME(buf, n, i)\n", lambda b, i: b[i]),
    "two calls in one expression": ("buf[i] + buf[0]", "    let r: u64 := NAME(buf, n, i) + NAME(buf, n, 0)\n    return r\n", lambda b, i: b[i] + b[0]),
    "an argument of a call": ("buf[buf[i]]", "    let r: u64 := NAME(buf, n, NAME(buf, n, i))\n    return r\n", lambda b, i: b[b[i]]),
    "in a condition": ("(if buf[i] == 3 then 1 else 0)", "    if NAME(buf, n, i) == 3 { return 1 }\n    return 0\n", lambda b, i: 1 if b[i] == 3 else 0),
    "where a vector is needed": ("0", "    let v: u32x4 := NAME(buf, n, i)\n    return 0\n", None),
}
RUN = tuple(p for p in POSITIONS if POSITIONS[p][2] is not None)


def text(name, position):
    returns, body, _ = POSITIONS[position]
    return CALLEE.replace("NAME", name) + CALLER_HEAD.replace("RETURNS", returns) + body.replace("NAME", name) + "}\n"


def lowered(src_text, entry="f", name=None, stores=()):
    """{(function, target): (instructions, calling convention, added clauses, error)}, with the whole word
    `name` put back to NAME everywhere, so that what two names give out can be compared."""
    def back(t):
        if t is None or name is None:
            return t
        return re.sub(rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])", "NAME", t)
    parsed = ode_unified.parse_unified(src_text, src="<names>", c_abi_fn=entry, stores=stores)
    out = {}
    for fn in parsed["fns"]:
        for arch, im in fn["impls"].items():
            out[(back(fn["name"]), arch)] = (tuple(back(l) for l in im["lines"]), back(im.get("calling_text")),
                                             tuple(back(c) for c in im["extra_clauses"]), back(im.get("hl_err")))
    return out


class FnNameTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_fn_names_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, src_text, arch, tag, c_abi=False, stores=()):
        src = os.path.join(self.td, f"{tag}.ode")
        with open(src, "w") as f:
            f.write(src_text)
        obj, proof = os.path.join(self.td, f"{tag}_{arch}.o"), os.path.join(self.td, f"{tag}_{arch}.proof")
        res = ode_audit.pack_verified(src, None, obj, proof, fn_name="f", target=arch, c_abi=c_abi, verifier="both", stores=stores)
        return obj, res

    def assert_shown(self, src_text, tag, stores=()):
        for arch in ARCHES:
            with self.subTest(tag, arch=arch):
                _, res = self.pack(src_text, arch, tag, stores=stores)
                self.assertEqual(res["verdict"], "shown", f"{tag} ({arch}): {res}")
                for v in VERIFIERS:
                    self.assertTrue(res["verifiers"][v]["ok"], f"{tag} ({arch}): {v}: {res['verifiers'][v]}")

    def test_01_the_name_of_a_function_does_not_show_in_what_is_given_out(self):
        self.assertGreaterEqual(len(BUILT_INS), 32)
        for must in ("ext4", "shl32", "store_u32x4", "prefetch_l1", "stream_u64x2", "u64_to_vec", "vprord", "zeros_u32x16"):
            self.assertIn(must, BUILT_INS)
        self.assertEqual(len(POSITIONS), 9)
        compared = 0
        for position in POSITIONS:
            want = lowered(text(PLAIN, position), name=PLAIN)
            self.assertEqual(sorted(want), sorted((f, a) for f in ("NAME", "f") for a in ARCHES), position)
            for arch in ARCHES:
                self.assertIsNone(want[("NAME", arch)][3], position)
                self.assertEqual(want[("f", arch)][3] is None, position in RUN, f"{position} ({arch}): {want[('f', arch)][3]}")
            for name in BUILT_INS + INSTRUCTIONS:
                with self.subTest(position, name=name):
                    self.assertEqual(lowered(text(name, position), name=name), want, f"`{name}`, {position}")
                compared += 1
        self.assertEqual(compared, 9 * (len(BUILT_INS) + len(INSTRUCTIONS)))
        # what the callers are compared with: each has a frame and the stack of its call
        for arch, call, frame, stack in (("x86_64", "call NAME", None, "stack 8"), ("arm64", "bl NAME", "str x30, [sp, 0]", "stack 16")):
            for position in RUN:
                lines, _, clauses, _ = lowered(text(PLAIN, position), name=PLAIN)[("f", arch)]
                if position == "the last call":
                    self.assertEqual((lines, clauses), ((("jmp" if arch == "x86_64" else "b") + " NAME",), ("stack 0",)), arch)
                    continue
                self.assertIn(call, lines, f"{position} ({arch})")
                self.assertEqual(clauses, (stack,), f"{position} ({arch})")           # and no `needs`
                if frame:
                    self.assertIn(frame, lines, f"{position} ({arch})")
        self.assertEqual(lowered(text(PLAIN, "two calls in one expression"), name=PLAIN)[("f", "x86_64")][0].count("call NAME"), 2)

    def test_02_the_callers_are_shown(self):
        for position in RUN:
            self.assert_shown(text(PLAIN, position), "plain_" + str(RUN.index(position)))
        for name in BUILT_INS:                                   # every built-in name, the call bound with no type written
            self.assert_shown(text(name, "bound, no type written"), "bound_" + name)
        for name in ("ext4", "store_u32x4", "vprord"):           # a vector operation, a statement, an instruction: every position
            for position in RUN:
                self.assert_shown(text(name, position), f"{name}_{RUN.index(position)}")

    def test_03_where_a_vector_is_needed_the_call_is_refused(self):
        for name in (PLAIN, "ext4", "u64_to_vec", "zeros_u32x16"):
            for arch in ARCHES:
                err = lowered(text(name, "where a vector is needed"))[("f", arch)][3]
                self.assertIsNotNone(err, f"`{name}` ({arch})")
                self.assertIn(f"line 13: `{name}` is a function: its call gives a number, and a `u32x4` is needed here", err)

    def test_04_an_inline_fn_named_as_a_built_in_is_the_one_used(self):
        inline = "inline fn NAME(a: u64, b: u64) -> u64 {\n    return a + b + 7\n}\n"
        caller = ("fn f(a: u64, b: u64) -> u64\n    requires a <= 100, b <= 100\n    returns a + b + 7\n    trace depends on a, b\n{\n"
                  "    let r := NAME(a, b)\n    return r\n}\n")
        want = lowered(inline.replace("NAME", PLAIN) + caller.replace("NAME", PLAIN), name=PLAIN)
        self.assertEqual(sorted(want), [("f", "arm64"), ("f", "x86_64")])
        for arch in ARCHES:
            self.assertIsNone(want[("f", arch)][3])
            self.assertFalse([l for l in want[("f", arch)][0] if l.split()[0] in ("call", "bl", "jmp", "b")], arch)   # no call: put in place
        for name in BUILT_INS:
            with self.subTest(name=name):
                self.assertEqual(lowered(inline.replace("NAME", name) + caller.replace("NAME", name), name=name), want)
        self.assert_shown(inline.replace("NAME", "ext4") + caller.replace("NAME", "ext4"), "inline_ext4")

    VEC = """\
def rot(w) { [ w[1], w[2], w[3], w[4] ] }
fn f(out: 16 bytes, inp: 32 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(rot(words(inp)))
{
    let x: u32x4 := inp.u32x4(0)
    let y: u32x4 := inp.u32x4(16)
    out.u32x4(0) := ext4(x, y)
}
"""
    LIB = CALLEE.replace("NAME", "ext4")
    BOTH = """\
use lib = "HASH"
def rot(w) { [ w[1], w[2], w[3], w[4] ] }
fn f(out: 16 bytes, inp: 32 bytes, buf: n bytes, n: number) -> u64
    requires disjoint(out, inp, buf, 1), 256 <= n, n <= 4096
    ensures out = bytes_of(rot(words(inp)))
    returns buf[7]
    trace depends on n
{
    let r := lib.ext4(buf, n, 7)
    let x: u32x4 := inp.u32x4(0)
    let y: u32x4 := inp.u32x4(16)
    out.u32x4(0) := ext4(x, y)
    return r
}
"""

    def test_05_a_built_in_stays_the_built_in_where_the_source_has_no_function_of_its_name(self):
        ext = {"x86_64": "vpalignr", "arm64": "ext"}
        got = lowered(self.VEC)
        for arch in ARCHES:
            lines, _, _, err = got[("f", arch)]
            self.assertIsNone(err, arch)
            self.assertEqual([l.split()[0] for l in lines].count(ext[arch]), 1, f"{arch}: {lines}")
            self.assertFalse([l for l in lines if l.split()[0] in ("call", "bl")], arch)
        self.assert_shown(self.VEC, "built_in_ext4")
        # a file the source uses has a function `ext4`: in the source `ext4` is the built-in, `lib.ext4` the function
        store = os.path.join(self.td, "store")
        os.makedirs(store, exist_ok=True)
        lib_path = os.path.join(store, "lib.ode")
        with open(lib_path, "w") as f:
            f.write(self.LIB)
        both = self.BOTH.replace("HASH", ode_unified.module_hash_file(lib_path))
        got = lowered(both, stores=(store,))
        for arch in ARCHES:
            lines, _, _, err = got[("f", arch)]
            self.assertIsNone(err, arch)
            self.assertEqual([l.split()[0] for l in lines].count(ext[arch]), 1, f"{arch}: {lines}")
            calls = [l for l in lines if l.split()[0] in ("call", "bl", "jmp", "b")]
            self.assertEqual(len(calls), 1, f"{arch}: {lines}")
            self.assertTrue(calls[0].endswith("__ext4"), calls[0])
        self.assert_shown(both, "built_in_and_lib_ext4", stores=(store,))

    VPAIR = """\
def vx(w) { [ w[0] ^ w[4], w[1] ^ w[5], w[2] ^ w[6], w[3] ^ w[7] ] }
fn NAME(out: 16 bytes, inp: 32 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(vx(words(inp)))
{
    let a: u32x4 := inp.u32x4(0) ^ inp.u32x4(16)
    out.u32x4(0) := a
}
fn f(out: 16 bytes, inp: 32 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(vx(words(inp)))
{
    NAME(out, inp)
}
"""
    DATA = """\
data NAME = 1, 2, 3, 4
def mixed(w) { [ w[0] ^ word(1), w[1] ^ word(2), w[2] ^ word(3), w[3] ^ word(4) ] }
fn f(out: 16 bytes, inp: 16 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(mixed(words(inp)))
for x86_64 {
    let x: u32x4 := inp.u32x4(0)
    out.u32x4(0) := x ^ const_u32x4(NAME)
}
"""

    DATA_ALONE = """\
data NAME = 1, 2, 3, 4
fn f(a: u64) -> u64
    requires a <= 10
    returns a
    trace depends on a
for x86_64 {
    let x: u32x4 := const_u32x4(NAME)
    return a
}
"""

    def test_07_what_the_processor_must_have_is_read_off_the_instructions_and_not_off_a_name(self):
        # an instruction that needs AVX still says so
        self.assertEqual(lowered(self.VEC)[("f", "x86_64")][2], ("needs avx", "stack 0"))
        self.assertEqual(lowered(self.VEC)[("f", "arm64")][2], ("stack 0",))
        # a function that needs AVX gives the need to its caller, whatever its name; and no name adds one
        want = lowered(self.VPAIR.replace("NAME", PLAIN), name=PLAIN)
        self.assertEqual(want[("NAME", "x86_64")][2], ("needs avx", "stack 0"))
        self.assertEqual(want[("f", "x86_64")][2], ("needs avx", "stack 8"))
        self.assertEqual(want[("f", "x86_64")][0], ("call NAME", "ret"))
        self.assertEqual(want[("f", "arm64")][2], ("stack 16",))
        for name in ("vpaddd", "vprord", "zmm3", "ext4", "store_u32x4"):
            with self.subTest(name=name):
                self.assertEqual(lowered(self.VPAIR.replace("NAME", name), name=name), want)
        self.assert_shown(self.VPAIR.replace("NAME", "vprord"), "vector_callee_vprord")
        # `data` named as an instruction of AVX-512, used by one of AVX
        want = lowered(self.DATA.replace("NAME", PLAIN), name=PLAIN)
        self.assertEqual(sorted(want), [("f", "x86_64")])
        self.assertIn("vmovaps xmm0, xmmword ptr [rip + #NAME]", want[("f", "x86_64")][0])
        self.assertEqual(want[("f", "x86_64")][2], ("needs avx", "stack 0"))
        for name in ("vprord", "zmm3", "vmovdqu32"):
            with self.subTest(data=name):
                self.assertEqual(lowered(self.DATA.replace("NAME", name), name=name), want)
        # the one instruction of AVX in a function is one that names `data`: it is read, the name is not
        alone = lowered(self.DATA_ALONE.replace("NAME", PLAIN), name=PLAIN)
        self.assertEqual(alone[("f", "x86_64")][0], ("vmovaps xmm1, xmmword ptr [rip + #NAME]", "mov rax, rdi", "ret"))
        self.assertEqual(alone[("f", "x86_64")][2], ("needs avx", "stack 0"))
        self.assertEqual(lowered(self.DATA_ALONE.replace("NAME", "vprord"), name="vprord"), alone)
        for tag, text_ in (("data_vprord", self.DATA), ("data_alone_vprord", self.DATA_ALONE)):
            src = os.path.join(self.td, tag + ".ode")
            with open(src, "w") as f:
                f.write(text_.replace("NAME", "vprord"))
            res = ode_audit.pack_verified(src, None, src + ".o", src + ".proof", fn_name="f", target="x86_64", verifier="both")
            self.assertEqual((res["verdict"], res["verifiers"]["odeverify"]["ok"], res["verifiers"]["verify2"]["ok"]), ("shown", True, True), tag)

    def test_08_where_the_functions_of_a_source_are_not_known(self):
        # every name that is no built-in operation's is a function's; a built-in's is the built-in
        table = {("mine", None): True, ("ext4", None): False,
                 ("mine", frozenset({"mine"})): True, ("ext4", frozenset({"ext4"})): True,
                 ("mine", frozenset()): False, ("ext4", frozenset()): False, ("ext4", frozenset({"mine"})): False}
        for (name, fns), want in table.items():
            self.assertIs(hl_ast._calls_a_fn(name, fns), want, f"{name}, {fns}")
        body = ["    let r := NAME(a, b)", "    return r + 1"]
        framed = ("sub sp, sp, 16", "str x30, [sp, 0]", "bl NAME", "mov x8, x0", "add x0, x8, 1", "ldr x30, [sp, 0]", "add sp, sp, 16", "ret")
        for name, fns in (("mine", None), ("mine", {"mine"}), ("ext4", {"ext4"})):
            res = ode_hl.lower_hl_block("f", "a: u64, b: u64", [l.replace("NAME", name) for l in body], 1, "arm64", fn_names=fns)
            self.assertEqual(tuple(l.replace(name, "NAME") for l in res["lines"]), framed, f"{name}, {fns}")
        vec = ["    let x: u32x4 := inp.u32x4(0)", "    let y: u32x4 := inp.u32x4(16)", "    out.u32x4(0) := ext4(x, y)"]
        for fns in (None, set(), {"mine"}):
            res = ode_hl.lower_hl_block("f", "out: 16 bytes, inp: 32 bytes", vec, 1, "arm64", fn_names=fns)
            self.assertEqual(res["lines"], ["ldr q0, [x1, 0]", "ldr q1, [x1, 16]", "ext v31.16b, v0.16b, v1.16b, 4", "str q31, [x0, 0]", "ret"], fns)
        with self.assertRaises(ode_hl.HLErr) as ctx:                             # `ext4` with numbers, and no function of the name
            ode_hl.lower_hl_block("f", "a: u64, b: u64", [l.replace("NAME", "ext4") for l in body], 1, "arm64", fn_names=None)
        self.assertIn("`a` has type `u64` where `u32x4` is required", str(ctx.exception))

    @unittest.skipUnless(IS_LINUX_X86 and (shutil.which("cc") or shutil.which("gcc")), "runs the x86-64 code on Linux x86-64")
    def test_06_native_results_of_the_callers(self):
        rng = random.Random(20261129)
        bufs = []
        for n, fill in ((256, 0), (256, 255), (256, None), (4096, 3), (4096, None), (1000, None)):     # the bounds of `requires`, and between
            bufs.append([rng.randrange(256) if fill is None else fill for _ in range(n)])
        ran = 0
        for name in ("ext4", "store_u32x4"):
            for position in RUN:
                tag = f"native_{name}_{RUN.index(position)}"
                obj, res = self.pack(text(name, position), "x86_64", tag, c_abi=True)
                self.assertEqual(res["verdict"], "shown", tag)
                py = POSITIONS[position][2]
                arrays, checks = [], []
                for k, data in enumerate(bufs):
                    n = len(data)
                    arrays.append(f"static const uint8_t b{k}[{n}] = {{{', '.join(map(str, data))}}};")
                    for i in (0, 1, n - 1, rng.randrange(n), rng.randrange(n)):
                        if position == "an argument of a call" and data[i] >= n:
                            continue                                                # (never: a byte is below 256 <= n)
                        checks.append(f"CHK({res['symbol']}(b{k}, {n}ULL, {i}ULL) == {py(data, i)}ULL);")
                self.assertEqual(len(checks), 5 * len(bufs))
                c_src = "\n".join([
                    "#include <stdint.h>", "#include <stdio.h>",
                    f"uint64_t {res['symbol']}(const uint8_t *, uint64_t, uint64_t);",
                    '#define CHK(c) do { if (!(c)) { fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; } } while (0)',
                    *arrays, "int main(void) {", *("    " + c for c in checks),
                    f'    printf("fn_names_native: OK %d\\n", {len(checks)});', "    return 0;", "}", ""])
                c_path, exe = os.path.join(self.td, tag + ".c"), os.path.join(self.td, tag)
                with open(c_path, "w") as f:
                    f.write(c_src)
                subprocess.run([shutil.which("cc") or shutil.which("gcc"), "-O1", "-o", exe, c_path, obj], check=True, capture_output=True, text=True)
                r = subprocess.run([exe], capture_output=True, text=True)
                self.assertEqual((r.returncode, r.stdout.strip()), (0, f"fn_names_native: OK {len(checks)}"), f"{tag}: {r.stderr}")
                ran += 1
        self.assertEqual(ran, 2 * len(RUN))


if __name__ == "__main__":
    unittest.main()
