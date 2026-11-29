"""Functions of a source may be written in any order.

A function is lowered after the functions it calls, whatever the order they are written in: its `stack`,
the registers it saves and its `needs` come from what its callees were lowered to. What is tested, on
x86-64 and AArch64:

- a caller written before its callee is `shown` by the verifier in Lean (`odeverify`) and the one in
  Rust (`ode-verify2`): two levels, three levels, a callee that calls itself, a callee with vectors;
- each function's instructions, calling convention and added clauses are the same in every order the
  functions can be written in (so nothing the compiler gives out depends on the order);
- the order of lowering itself: callees first; a source written callees first is lowered as written;
- an explicit `stack` on a caller written first is held against its own frame plus its callees', at the
  exact bound and one step below it;
- a caller of a function whose `stack` is a formula of an argument gets a formula the statement reads:
  the callee's, with the caller's own frame added to its number, exact to the step;
- a ring of calls through two functions is refused as before, for the reason it was refused for;
- on Linux x86-64 the compiled code of a source written callers first is run, and its results compared
  with ones computed here.
"""
import itertools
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

import ode_audit
import ode_hl
import ode_tool
import ode_unified

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")

DEFS = """\
def s3(b, i) { b[i] + b[i + 1] + b[i + 2] }
def any_nz(a, d) { if d == 0 then 0 else if a[d - 1] != 0 then 1 else any_nz(a, d - 1) }
def vx(w) { [ w[0] ^ w[4], w[1] ^ w[5], w[2] ^ w[6], w[3] ^ w[7] ] }
"""

# A chain of three: rd12 calls rd6 twice, rd6 calls rd3 twice. rd3 and rd6 have frames of their own.
RD3 = """\
fn rd3(buf: n bytes, n: number, idx: u64) -> u64
    requires 3 <= n, n <= 4096, idx + 3 <= n
    returns s3(buf, idx) below 766
    trace depends on n, idx
{
    stack var a: u64 := buf[idx]
    stack var b: u64 := buf[idx + 1]
    let c: u64 := buf[idx + 2]
    return a + b + c
}
"""
RD6 = """\
fn rd6(buf: n bytes, n: number, idx: u64) -> u64
    requires 6 <= n, n <= 4096, idx + 6 <= n
    returns s3(buf, idx) + s3(buf, idx + 3) below 1531
    trace depends on n, idx
{
    stack var lo: u64 := rd3(buf, n, idx)
    let hi: u64 := rd3(buf, n, idx + 3)
    return lo + hi
}
"""
RD12 = """\
fn rd12(buf: n bytes, n: number) -> u64
    requires 12 <= n, n <= 4096
    returns (s3(buf, 0) + s3(buf, 3)) + (s3(buf, 6) + s3(buf, 9))
    trace depends on n
{
    let x0: u64 := rd6(buf, n, 0)
    let x1: u64 := rd6(buf, n, 6)
    return x0 + x1
}
"""
CHAIN = {"rd3": RD3, "rd6": RD6, "rd12": RD12}

# A function that calls itself, and one that ends by calling it: the second one's `stack` is the first one's
# formula, of the argument passed.
REC = """\
fn rec_any(a: n bytes, n: u64, d: u64) -> u64
    requires d <= n, n <= 64
    returns any_nz(a, d)
    decreases d
    trace depends on a, n, d
    stack 48 + 48 * d
{
    if d == 0 { return 0 }
    let idx := d - 1
    let rest: u64 := rec_any(a, n, idx)
    if a[idx] != 0 { return 1 }
    return rest
}
"""
REC_TOP = """\
fn top_any(a: n bytes, n: u64) -> u64
    requires n <= 64
    returns any_nz(a, n)
    trace depends on a, n
{
    return rec_any(a, n, n)
}
"""

# The same with a plain call (the caller's own frame comes on top of the callee's formula), and one more
# function between: each one's `stack` is worked out from the one it calls.
REC_CALL = """\
fn mid_any(a: n bytes, n: u64) -> u64
    requires n <= 64
    returns any_nz(a, n)
    trace depends on a, n
{
    let r: u64 := rec_any(a, n, n)
    return r
}
"""
REC_CALL_TOP = """\
fn top_mid(a: n bytes, n: u64) -> u64
    requires n <= 64
    returns any_nz(a, n)
    trace depends on a, n
{
    stack var keep: u64 := n
    let r: u64 := mid_any(a, n)
    if keep == 0 { return 0 }
    return r
}
"""

# A callee with vectors: on x86-64 it needs AVX, and so does whoever calls it.
VLEAF = """\
fn vleaf(out: 16 bytes, inp: 32 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(vx(words(inp)))
{
    var a: u32x4 := inp.u32x4(0)
    let b: u32x4 := inp.u32x4(16)
    a ^= b
    out.u32x4(0) := a
}
"""
VTOP = """\
fn vtop(out: 16 bytes, inp: 32 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(vx(words(inp)))
{
    vleaf(out, inp)
}
"""

# Two functions that call each other.
PING = """\
fn ping(n: u64) -> u64
    requires n <= 100
    returns 0
    decreases n
    trace depends on n
{
    if n == 0 { return 0 }
    return pong(n - 1)
}
"""
PONG = PING.replace("ping", "PONG").replace("pong", "ping").replace("PONG", "pong")


def source(*items):
    return DEFS + "\n" + "\n".join(items)


def lowered(text, entry):
    """{(function, target): (its instructions, its calling convention, its added clauses, its error)} and
    the order the functions were lowered in, as [(function, target)]."""
    order = []
    real = ode_hl.lower_hl_block

    def traced(fn_name, raw_params, lines, first_line, arch, **kw):
        order.append((fn_name, arch))
        return real(fn_name, raw_params, lines, first_line, arch, **kw)

    ode_hl.lower_hl_block = traced
    try:
        parsed = ode_unified.parse_unified(text, src="<order>", c_abi_fn=entry)
    finally:
        ode_hl.lower_hl_block = real
    out = {}
    for fn in parsed["fns"]:
        for im in fn["impls"].values():
            out[(fn["name"], im["arch"])] = (tuple(im["lines"]), im.get("calling_text"), tuple(im["extra_clauses"]), im.get("hl_err"))
    return out, order, [f["name"] for f in parsed["fns"]]


class FnOrderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_fn_order_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, text, entry, arch, tag, c_abi=False):
        src = os.path.join(self.td, f"{tag}.ode")
        with open(src, "w") as f:
            f.write(text)
        obj, proof = os.path.join(self.td, f"{tag}_{arch}.o"), os.path.join(self.td, f"{tag}_{arch}.proof")
        res = ode_audit.pack_verified(src, None, obj, proof, fn_name=entry, target=arch, c_abi=c_abi, verifier="both")
        return obj, res

    def shown(self, text, entry, tag):
        for arch in ARCHES:
            with self.subTest(tag, arch=arch):
                _, res = self.pack(text, entry, arch, tag)
                self.assertEqual(res["verdict"], "shown", f"{tag} ({arch}): {res}")
                for v in VERIFIERS:
                    self.assertTrue(res["verifiers"][v]["ok"], f"{tag} ({arch}): {v}: {res['verifiers'][v]}")

    def test_01_a_caller_written_before_its_callee_is_shown(self):
        self.shown(source(RD6, RD3), "rd6", "two_caller_first")
        self.shown(source(RD12, RD6, RD3), "rd12", "three_callers_first")
        self.shown(source(RD6, RD12, RD3), "rd12", "three_mixed")
        self.shown(source(REC_TOP, REC), "top_any", "caller_of_one_that_calls_itself")
        self.shown(source(VTOP, VLEAF), "vtop", "caller_of_one_with_vectors")

    def test_02_the_same_programs_written_callees_first_are_shown(self):
        # (They were before; if these fail, test_01 says nothing about order.)
        self.shown(source(RD3, RD6, RD12), "rd12", "three_callees_first")
        self.shown(source(REC, REC_TOP), "top_any", "callee_that_calls_itself_first")
        self.shown(source(VLEAF, VTOP), "vtop", "callee_with_vectors_first")

    def test_03_what_the_compiler_gives_out_is_the_same_in_every_order(self):
        base, _, _ = lowered(source(RD3, RD6, RD12), "rd12")
        self.assertEqual(sorted(base), sorted((f, a) for f in CHAIN for a in ARCHES))
        for fn, arch in base:
            self.assertIsNone(base[(fn, arch)][3], f"{fn} ({arch})")
        seen = 0
        for perm in itertools.permutations(CHAIN):
            with self.subTest(order=perm):
                got, _, names = lowered(source(*(CHAIN[f] for f in perm)), "rd12")
                self.assertEqual(names, list(perm))                          # the list keeps the order written
                for key in base:
                    self.assertEqual(got[key], base[key], f"{key} differs when written in the order {perm}")
            seen += 1
        self.assertEqual(seen, 6)
        for a, b, entry in ((source(REC, REC_TOP), source(REC_TOP, REC), "top_any"), (source(VLEAF, VTOP), source(VTOP, VLEAF), "vtop")):
            with self.subTest(entry):
                first, _, _ = lowered(a, entry)
                second, _, _ = lowered(b, entry)
                self.assertEqual(first, second, entry)
        # what a caller takes from its callees, said outright (and so the same in both orders):
        with self.subTest("needs"):
            vec, _, _ = lowered(source(VTOP, VLEAF), "vtop")
            self.assertIn("needs avx", vec[("vleaf", "x86_64")][2])
            self.assertIn("needs avx", vec[("vtop", "x86_64")][2])
        with self.subTest("stack formula"):
            rec, _, _ = lowered(source(REC_TOP, REC), "top_any")
            for arch in ARCHES:
                stacks = [c for c in rec[("top_any", arch)][2] if c.startswith("stack ")]
                self.assertEqual(len(stacks), 1, rec[("top_any", arch)][2])
                self.assertEqual(stacks[0], "stack 48 + 48 * n")             # the callee's formula, of the argument passed

    def test_04_callees_are_lowered_first_and_a_source_written_so_is_lowered_as_written(self):
        for perm in itertools.permutations(CHAIN):
            _, order, _ = lowered(source(*(CHAIN[f] for f in perm)), "rd12")
            for arch in ARCHES:
                seq = [f for f, a in order if a == arch]
                self.assertEqual(sorted(seq), sorted(CHAIN), f"{perm} ({arch}): each function once")
                self.assertLess(seq.index("rd3"), seq.index("rd6"), f"{perm} ({arch})")
                self.assertLess(seq.index("rd6"), seq.index("rd12"), f"{perm} ({arch})")
                if perm == ("rd3", "rd6", "rd12"):
                    self.assertEqual(seq, list(perm), arch)                  # written callees first: lowered as written
        # two that do not call each other keep the order they are written in, before or after their caller
        # (not the order it calls them in: it calls rd3 first)
        other = RD3.replace("rd3", "rd3b")
        both = RD6.replace("rd3(buf, n, idx + 3)", "rd3b(buf, n, idx + 3)")
        self.assertIn("rd3b(", both)
        for items, want in (((other, RD3, both), ["rd3b", "rd3", "rd6"]), ((RD3, other, both), ["rd3", "rd3b", "rd6"]),
                            ((both, other, RD3), ["rd3b", "rd3", "rd6"]), ((both, RD3, other), ["rd3", "rd3b", "rd6"])):
            _, order, _ = lowered(source(*items), "rd6")
            self.assertEqual([f for f, a in order if a == "x86_64"], want)

    def stack_of(self, text, entry, arch):
        got, _, _ = lowered(text, entry)
        stacks = [c for c in got[(entry, arch)][2] if c.startswith("stack ")]
        self.assertEqual(len(stacks), 1, got[(entry, arch)][2])
        return int(stacks[0].split()[1])

    def test_05_an_explicit_stack_on_a_caller_written_first_counts_its_callees(self):
        for arch in ARCHES:
            need = self.stack_of(source(RD12, RD6, RD3), "rd12", arch)
            own3 = self.stack_of(source(RD3), "rd3", arch)
            self.assertGreater(own3, 0)
            self.assertGreater(need, own3)                                    # more than the innermost frame alone
            at = source(RD12.replace("    trace depends on n\n", f"    trace depends on n\n    stack {need}\n"), RD6, RD3)
            _, res = self.pack(at, "rd12", arch, f"stack_at_{arch}")
            self.assertEqual(res["verdict"], "shown", f"stack {need} ({arch}): {res}")
            below = source(RD12.replace("    trace depends on n\n", f"    trace depends on n\n    stack {need - 8}\n"), RD6, RD3)
            with self.assertRaises((SystemExit, ode_unified.UnifiedErr, ode_hl.HLErr)) as ctx:
                self.pack(below, "rd12", arch, f"stack_below_{arch}")
            said = str(ctx.exception)
            self.assertIn(f"lowered stack usage is {need} bytes, exceeding explicit `stack {need - 8}`", said, arch)
            self.assertRegex(said, r"callees \d+ B", arch)

    def test_08_the_stack_of_a_caller_of_a_function_whose_stack_is_a_formula(self):
        for items in ((REC, REC_CALL, REC_CALL_TOP), (REC_CALL_TOP, REC_CALL, REC)):
            got, _, _ = lowered(source(*items), "top_mid")
            for arch in ARCHES:
                with self.subTest(written=[i.split("(")[0] for i in items], arch=arch):
                    step = 8 if arch == "x86_64" else 16
                    numbers = {}
                    for fn in ("mid_any", "top_mid"):
                        stacks = [c for c in got[(fn, arch)][2] if c.startswith("stack ")]
                        self.assertEqual(len(stacks), 1, got[(fn, arch)][2])
                        self.assertRegex(stacks[0], r"^stack \d+ \+ 48 \* n$", fn)          # NUMBER + STEP * ARGUMENT, as the statement reads it
                        numbers[fn] = int(stacks[0].split()[1])
                    self.assertGreater(numbers["mid_any"], 48)                              # the callee's 48 and its own frame
                    self.assertGreater(numbers["top_mid"], numbers["mid_any"])
                    _, res = self.pack(source(*items), "top_mid", arch, "formula")
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    for v in VERIFIERS:
                        self.assertTrue(res["verifiers"][v]["ok"], f"{arch}: {v}")
                    # exact: the same number written out is shown, one step less is refused for the stack
                    def with_stack(k):
                        return source(*[i.replace("    trace depends on a, n\n{\n    stack var keep", f"    trace depends on a, n\n    stack {k} + 48 * n\n{{\n    stack var keep") for i in items])
                    self.assertIn(f"stack {numbers['top_mid']} + 48 * n", with_stack(numbers["top_mid"]))
                    _, res = self.pack(with_stack(numbers["top_mid"]), "top_mid", arch, "formula_at")
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    with self.assertRaises(ode_audit.PackProofError) as ctx:
                        self.pack(with_stack(numbers["top_mid"] - step), "top_mid", arch, "formula_below")
                    exc = ctx.exception
                    diag, _ = ode_tool.format_source_diagnostic({exc.fn_sym: exc.info}, exc.pc, exc.fn_sym, exc.reason, target=exc.target,
                                                                contract=exc.contract, spec_text=exc.spec_text)
                    self.assertEqual(exc.fn_sym, "top_mid")
                    self.assertIn("mid_any", diag.split("lowered:")[1].splitlines()[0])       # at the call
                    self.assertIn("stack budget exhausted", diag)

    def test_06_a_ring_of_calls_is_refused_as_before(self):
        for items in ((PING, PONG), (PONG, PING)):
            for arch in ARCHES:
                with self.assertRaises(SystemExit) as ctx:
                    self.pack(source(*items), "ping", arch, "ring", c_abi=True)
                self.assertIn("a ring of calls", str(ctx.exception), arch)
            _, order, _ = lowered(source(*items), "ping")                     # and lowering ends, each function once
            self.assertEqual(sorted(order), sorted((f, a) for f in ("ping", "pong") for a in ARCHES))

    @unittest.skipUnless(IS_LINUX_X86 and (shutil.which("cc") or shutil.which("gcc")), "runs the x86-64 code on Linux x86-64")
    def test_07_native_results_of_a_source_written_callers_first(self):
        obj12, res12 = self.pack(source(RD12, RD6, RD3), "rd12", "x86_64", "native_chain", c_abi=True)
        objc, resc = self.pack(source(REC_TOP, REC), "top_any", "x86_64", "native_rec", c_abi=True)
        objm, resm = self.pack(source(REC_CALL_TOP, REC_CALL, REC), "top_mid", "x86_64", "native_mid", c_abi=True)
        self.assertEqual((res12["verdict"], resc["verdict"], resm["verdict"]), ("shown", "shown", "shown"))
        rng = random.Random(20261129)
        arrays, checks = [], []
        for k, (n, fill) in enumerate([(12, 0), (12, 255), (12, None), (13, None), (4096, 255), (4096, None)]):   # the bounds of `requires`
            data = [rng.randrange(256) if fill is None else fill for _ in range(n)]
            arrays.append(f"static const uint8_t a{k}[{n}] = {{{', '.join(map(str, data))}}};")
            checks.append(f"CHK({res12['symbol']}(a{k}, {n}ULL) == {sum(data[:12])}ULL);")
        for k, (n, fill) in enumerate([(0, None), (1, 0), (1, 7), (64, 0), (64, 255), (64, None), (33, None), (64, None), (64, None)]):
            data = [(rng.randrange(40) == 0) * 9 if fill is None else fill for _ in range(n)]
            arrays.append(f"static const uint8_t c{k}[{max(n, 1)}] = {{{', '.join(map(str, data)) or '0'}}};")
            checks.append(f"CHK({resc['symbol']}(c{k}, {n}ULL) == {1 if any(data) else 0}ULL);")
            checks.append(f"CHK({resm['symbol']}(c{k}, {n}ULL) == {1 if any(data) else 0}ULL);")
        c_src = "\n".join([
            "#include <stdint.h>", "#include <stdio.h>",
            f"uint64_t {res12['symbol']}(const uint8_t *, uint64_t);",
            f"uint64_t {resc['symbol']}(const uint8_t *, uint64_t);",
            f"uint64_t {resm['symbol']}(const uint8_t *, uint64_t);",
            '#define CHK(c) do { if (!(c)) { fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; } } while (0)',
            *arrays, "int main(void) {", *("    " + c for c in checks),
            f'    printf("fn_order_native: OK %d\\n", {len(checks)});', "    return 0;", "}", ""])
        c_path, exe = os.path.join(self.td, "run_native.c"), os.path.join(self.td, "run_native")
        with open(c_path, "w") as f:
            f.write(c_src)
        subprocess.run([shutil.which("cc") or shutil.which("gcc"), "-O1", "-o", exe, c_path, obj12, objc, objm], check=True, capture_output=True, text=True)
        r = subprocess.run([exe], capture_output=True, text=True)
        self.assertEqual((r.returncode, r.stdout.strip()), (0, f"fn_order_native: OK {len(checks)}"), r.stderr)


if __name__ == "__main__":
    unittest.main()
