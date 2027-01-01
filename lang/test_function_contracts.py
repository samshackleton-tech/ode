#!/usr/bin/env python3
"""Each verifier reads the contract of a function itself.

What `FnRead.lean` and `fn_read.rs` make of a contract is compared line by line with each other and with the lines the
prover is given. (`test_meaning.py` holds those lines against what the text means.) Then: what they refuse, and that
nothing that comes with the code can change what is verified."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in (HERE, ROOT / "proof-core", ROOT / "core", ROOT / "kcheck", ROOT / "arm64", ROOT / "advice"):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import accord1
import ode
import ode_audit
import ode_canon
import ode_proof_view
import statement
import test_meaning
from delivered import File
from elf_fixture import rebound
from ode2_parse import Ode2ParseErr, OWN_NAMES, SHARED, parse_acc
from ode_canon import accord_symbol, blake3_b32 as id_of
from test_meaning import VERIFIERS

# Every kind of line a contract can come to, and each way of writing a type.
KINDS = """\
contract (a: [2]u32, i: u64) -> u64 { ensures result < 5 reveal i / 8 reveal a[1] stack(0) }
contract (a: [2]u32, i: u64) -> vartime u64 { ensures !(result >= 5) && result != i reveal i stack(0) }
contract (b: u64 in 0..2, i: {x: u64 | x < 9 && 2 * x <= 12}) -> bool { ensures if b == 1 { result } else { i == 3 } stack(0) }
contract (b: vartime u64 in 0..2, i: {x: u64 in 1..90 | x <= 80}) -> bool { ensures result == (b == 1) stack(0) }
contract (x: u64, y: u64) -> u64 { requires aligned(x, 16), x - 3 * y > 5 requires x == 2 * y + 1 ensures result == x stack(64) }
contract (x: u64 in 3..) -> u64 in 3.. { ensures result == x stack(0) }
contract (x: vartime u64 in ..7, y: u64 in 0..256, z: u64) -> u64 in 1..=9 { ensures result == x + 1 stack(0) }
contract (out a: [16]u8, b: []u8, c: [8]u8) { requires disjoint(a, b, c, 64), aligned(a, 8), aligned(b, 8), c.u32(4) <= 9, c[1] < 7
    ensures a == [0 for i in 0..16] ensures a.u16(2) < 4 && a[15] <= 3 stack(64 + 16 * bits((b.len - 3) / 2)) }
const K: u64 = 1000 const M: u32 = 100 contract (x: u64 in 0..4294967296, y: u64) -> u32 { requires y < K requires 3 * y + 5 <= 80 ensures result == u32(x) +% M stack(16 + 8 * y) }
spec fn g(a: [4]u32) -> [2]u32 { [a[0], a[3]] } contract (mut a: [4]u32, k: u64) { ensures a[0..2] == g(old(a)), a[2..4] == [u32(k + 1), u32((k + 1) >> 32)] needs(avx, avx512) decreases k stack(0) }
contract (out a: [4]u32, b: [4]u32) { ensures a[0..2] == b[1..3] ensures a[2..4] == b[0..2] stack(0) }
contract (x: u64 in 0..4294967296, y: u64 in 0..4294967296) -> u32 { ensures result == u32(x) *% u32(y) stack(0) }
contract (out a: [2]u16, out b: [3]u64, x: u64 in 0..65536) { ensures a == [x, 5], b == [x, 1, 2] stack(0) }
contract (out a: [8]u8, b: [2]u32) -> u32 { ensures a == bytes_of([b[1], b[0]]) ensures result == b[1] +% b[0] stack(0) }
contract (mut a: [2]u64, mut b: [2]vartime u8) { ensures a == [old(a)[1], old(a)[0]] ensures b == old(b) with [0: 7] stack(0) }
contract (mut a: [2]u64) { requires a[0] < 65 ensures a == [old(a)[0], 7], a[0] < 65, a[1] <= 9 stack(0) }
contract (mut a: [16]u8) { requires a.u16(2) < 65 ensures a == old(a) with [0: 7], a.u64(8) <= 9 stack(0) }
contract (mut a: []u32, b: []u32, c: []u8, mut d: [4]u8, e: [4]u8) { requires may_overlap(b, a), same_or_disjoint(d, c), same_or_disjoint(e, d), disjoint(d, e, 1), a.len == b.len ensures a == b, d == e stack(0) }
contract (mut a: [2]u8, b: [2]u8, c: [2]u8) { requires disjoint(a, b, 1), may_overlap(b, a), same_or_disjoint(a, c), disjoint(c, a, 1) ensures a == b stack(0) }
contract (k: [2]u32, b: []u8, mut a: [4]u8, x: u64) -> bool { ensures a == [x % 256, 0, 0, 0] ensures result == (x == u64(k[1]) && b.len > u64(old(a)[3])) stack(0) }
contract (x: u64, y: vartime u64) -> vartime u64 { ensures result == (if x / 8 == y { 5 } else { y }) reveal x / 8 stack(0) }
contract (x: vartime u64, y: vartime u64) -> vartime bool { ensures result == (x / 8 == y) stack(0) }
contract (mut a: [8]u8, k: u64 in 0..256) -> u8 { ensures a == [old(a)[7 - j] ^ u8(k) for j in 0..8], result == old(a)[0] stack(0) }
"""
KINDS = [t for t in KINDS.replace("\n    ", " ").splitlines()]

REFUSED = {
    "a definition that is not there": "contract (x: u64) -> u64 { ensures result == f(x) stack(0) }",
    "a name that is not there": "contract (x: u64) -> u64 { ensures result == y stack(0) }",
    "a `mut` array as it is after the call": "contract (mut a: [2]u32) { ensures a == [a[1], old(a)[1]] stack(0) }",
    "what an `out` array held": "contract (out a: [2]u32) { ensures a == [old(a)[1], 0] stack(0) }",
    "an array that is not promised": "contract (out a: [2]u32, out b: [2]u32) { ensures a == [1, 2] stack(0) }",
    "an array promised twice": "contract (out a: [2]u32) { ensures a == [1, 2] ensures a == [1, 3] stack(0) }",
    "parts with a gap": "contract (out a: [4]u32) { ensures a[0..1] == [1] ensures a[2..4] == [1, 2] stack(0) }",
    "parts that stop short": "contract (out a: [4]u32) { ensures a[0..2] == [1, 2] stack(0) }",
    "an empty part": "contract (out a: [4]u8) { ensures a[0..0] == [] ensures a[0..4] == [1, 2, 1, 2] stack(0) }",
    "words of six bytes": "contract (a: [6]u8) -> u32 { ensures result == words(a)[0] stack(0) }",
    "words of so many bytes as the caller gives": "contract (a: []u8) -> u32 { ensures result == words(a)[0] stack(0) }",
    "words between places that are no numbers": "contract (a: []u8, x: u64) -> u32 { ensures result == words(a[4 * x .. 4 * x + 4])[0] stack(0) }",
    "no promise": "contract (x: u64) { stack(0) }",
    "nothing said of the result": "contract (x: u64) -> u64 { ensures x == x stack(0) }",
    "no stack": "contract (x: u64) -> u64 { ensures result == x }",
    "two stacks": "contract (x: u64) -> u64 { ensures result == x stack(0) stack(8) }",
    "two parameters of one name": "contract (x: u64, x: u64) -> u64 { ensures result == x stack(0) }",
    "a parameter that has the name of a length": "contract (a: []u8, a_len: u64) -> u64 { ensures result == a.len stack(0) }",
    "a range past the type": "contract (x: u64) -> u8 in 0..300 { ensures result == 299 stack(0) }",
    "an empty range": "contract (x: u64 in 5..5) -> u64 { ensures result == x stack(0) }",
    "an ask about an out array": "contract (out a: [2]u32) { requires a[0] < 5 ensures a == [1, 2] stack(0) }",
    "a boundary that is no power of two": "contract (x: u64) -> u64 { requires aligned(x, 12) ensures result == x stack(0) }",
    "two arrays of which both are only read, that may overlap": "contract (a: [2]u8, b: [2]u8) -> u64 { requires may_overlap(a, b) ensures result == 1 stack(0) }",
    "two arrays of which both are written, that may be one": "contract (mut a: [2]u8, mut b: [2]u8) { requires same_or_disjoint(a, b) ensures a == old(b), b == old(b) stack(0) }",
    "an `out` array that may overlap": "contract (out a: [2]u8, b: [2]u8) { requires may_overlap(a, b) ensures a == b stack(0) }",
    "an array and a number that may overlap": "contract (mut a: [2]u8, x: u64) { requires may_overlap(a, x) ensures a == old(a) stack(0) }",
    "three arrays that may overlap": "contract (mut a: [2]u8, b: [2]u8, c: [2]u8) { requires may_overlap(a, b, c) ensures a == old(a) stack(0) }",
    "an ask about result": "contract (x: u64) -> u64 { requires result < 9 ensures result == x stack(0) }",
    **{f"a definition called `{name}`": f"spec fn {name}(x: u64) -> u32 {{ 7 }} contract (x: u64) -> u32 {{ ensures result == {name}(x) stack(0) }}"
       for name in sorted(OWN_NAMES - SHARED - {"result", "aligned", "disjoint"})},    # (These are no functions, and a contract in canonical form has no such definition.)
    "a parameter with the name of a constant": "const K: u64 = 5 contract (K: u64) -> u64 { ensures result == K stack(0) }",
    "registers of its own": "contract (x: u64) -> u64 { ensures result == x stack(0) calling(in: [rdx], out: rax) }",
    "text after it": "contract (x: u64) -> u64 { ensures result == x stack(0) } contract (x: u64) -> u64 { ensures result == 0 stack(0) }",
    "a feature that no processor has": "contract () -> u64 { ensures result == 1 needs(AVX) stack(0) }",
    "features of two processors": "contract () -> u64 { ensures result == 1 needs(avx, sha3) stack(0) }",
    "features of one, and arguments for the other": "contract (a: []u8, b: []u8, c: []u8, d: []u8) -> u64 { ensures result == 1 needs(avx) stack(0) }",
    **{f"`[{n}]{t}`, too long to lie in memory": f"contract (a: [{n}]{t}, x: u64) -> u64 {{ ensures result == x stack(0) }}" for n in (2 ** 60, 2 ** 63, 2 ** 64) for t in ("u8", "u32", "u64")},
    **{f"a definition of `[{n}]u32`, longer than any array": f"spec fn f(a: [{n}]u32) -> u32 {{ a[0] }} contract (a: [2]u32) -> u32 {{ ensures result == f(a) stack(0) }}" for n in (2 ** 60, 2 ** 64)},
    "a clause that is not known": "contract (x: u64) -> u64 { ensures result == x assumes x < 5 stack(0) }",
}

# One thing after another that a contract could say, whether or not it may: for each type a parameter, a result, an array to write; and each clause.
TYPES = [t for one in ("u8", "u16", "u32", "u64", "nat", "bool") for t in (one, f"[4]{one}", f"[]{one}")] + [
    "[2][2]u8", "[][2]u8", "[0]u8", "u8 in 0..9", "u64 in 5..", "nat in 0..9", "bool in 0..1", "u8 in 0..300", "u64 in 9..5", "u64 in 5..5", "[4]u8 in 0..9",
    *(f"{{ y: {t} }}" for t in ("u64 | y < 5", "u64 | y < 5 || y == 9", "u64 | y * y < 5", "bool | y", "u64 in 0..20 | y != 5", "u64 | y % 2 == 0"))]
SAID = {
    "requires": """x < 5; x != 5; x == y; x + y <= a.len; x * y < 9; x < 5 || y < 5; !(x < 5); f; !f; f == true; a.len == 4; b[3] < 9; b.u64(8) < 9; b.u64(9) < 9;
        b.u32(2) <= 9; b.u32(x) < 9; a[0] < 9; w[1] < 9; w.u64(0) < 9; q[1] < 9; q.u64(8) < 9; x % 2 == 0; x / 2 < 9; 2 * x + 1 <= y; aligned(a, 16); aligned(x, 1);
        aligned(a, 3); aligned(a, y); aligned(z, 4); disjoint(a, b, 1); disjoint(a, b, 3); disjoint(a, a, 1); disjoint(a, x, 1); disjoint(a, b, w, 8); may_overlap(a, b); same_or_disjoint(b, w); true; false;
        b == b; select(f, x, y) < 9; x < a.len && y < 5; (x < 5) == true; x - y < 5; u8(x) < 5; result < 5; u32(x) < 4; x < 18446744073709551615""",
    "reveal": "x; a; a.len; b[0]; b.u32(4); x < 5; f; [x, y]; w; x + 1; result",
    "ensures": """result == x; result < 5; result <= x || result == 9; !(result < 5); result == x, result < 9; if f { result == 1 } else { result == 2 }; result == if f { 1 } else { 2 }; result == a[0];
        true; f; result == old(x); result == b.u64(0); result == b.u16(x); result == q.u64(0); x < 5; result == result; result + 1 == x; result == bits(x); a == b;
        result == w[0], result < 7 && result > 1; select(f, result == 1, result == 2); result == 1, result == 1; result == 1, result == 2; a[0] == 1; result < a.len""",
    "stack": """0; 7; 8; 1 + 2; x; 64 + 16 * x; 64 + 16 * bits(x); 64 + 16 * bits(x / 8); 64 + 16 * bits((x - 1) / 8); 64 + 16 * (x / 8); 16 * x; 64 + x * 16; 64 + 16 * bits(x * 2);
        64 + 16 * a.len; 64 + 16 * bits((a.len - 3) / 2); 9223372036854775807; 9223372036854775808; 64 + 9223372036854775808 * x; 18446744073709551616""",
    "decreases": "x; a.len; x + 1; x - y; f; 5",
    "needs": "avx; sha3; avx, sha3; avx, avx; AVX; ",
}
GIVEN = {"x": "u64", "y": "u64", "f": "bool", "a": "[]u8", "b": "[16]u8", "w": "[4]u32", "q": "[2]u64"}
OF_PROGRAMS = {
    "requires": "stdin.len <= 9; stdin.len < 9; stdin.len < 0; stdin.len <= 18446744073709551615; stdin.len <= 18446744073709551616; stdin.len < 18446744073709551616; stdin.len <= 9, stdin.len <= 8; 9 >= stdin.len; stdin[0] < 4; stdin.len <= 4 + 5; true",
    "ensures": "stdout == stdin; stdin == stdout; stdout == [1]; stdout == [300]; stdout == le_bytes(4, [1, 2]); stdout == [true]; stdout == [stdin.u32(0) % 9]; stdout.len < 9",
    "stack": "0; 8; 16; 1 + 15; 9223372036854775808; 18446744073709551616; stdin.len", "needs": "avx; ", "reveal": "stdin",
}


def said(what, wide):
    """A contract for each thing in one of the two tables above, with nothing else in it than what every contract has."""
    for kind, all_of_it in what.items():
        for e in all_of_it.split(";"):
            of = {"ensures": f"ensures {'result == 1' if wide else 'stdout == stdin'}", "stack": "stack(0)", kind: f"{kind}({e.strip()})" if kind in ("stack", "needs") else f"{kind} {e.strip()}"}
            given = ", ".join(f"{x}: {t}" for x, t in GIVEN.items() if re.search(rf"\b{x}\b", e))
            yield (f"contract ({given}) -> u64" if wide else "executable") + f" {{ {' '.join(of.values())} }}"


def typed():
    for t in TYPES:
        ones = "[true, true, true, true]" if "]bool" in t else "[1, 1, 1, 1]" if t[0] == "[" else "true" if "bool" in t else "6"
        for v in (t, t.replace("]u", "]vartime u").replace("]b", "]vartime b") if t[0] == "[" else f"vartime {t}"):
            yield f"contract (x: {v}) -> u64 {{ ensures result == 1 stack(0) }}"
            yield f"contract () -> {v} {{ ensures result == {ones} stack(0) }}"
            if t[0] == "[": yield from (f"contract ({mode} x: {v}) {{ ensures x == {ones} stack(0) }}" for mode in ("out", "mut"))
    for n in (6, 7, 8, 9): yield f"contract ({', '.join(f'x{i}: u64' for i in range(n))}) -> u64 {{ ensures result == x0 stack(0) }}"


PROGRAM = """\
spec fn four(x: u64) -> nat { 4 * x }

fn twice(x: u64) -> u64
    requires x < 1000
    ensures result == 2 * x
    stack(0)
{
    return x + x
}

extern "C" fn go(x: u64, y: u64) -> u64
    requires x < 500
    ensures result == four(x)
    stack(64)
{
    let t = twice(x)
    return twice(t)
}
"""


def run(exe, *args):
    r = subprocess.run([str(exe), *map(str, args)], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def lines_of(text):
    """The lines the prover is given for a contract; a constant's name as the number it is."""
    spec = ode.Spec(text)
    (name,) = spec.contracts
    rows = statement.contract_lines(spec.contracts[name], name, spec.consts) + [*statement.definitions(text).values()]
    for c, v in spec.consts.items():
        rows = [r.replace(f"(call {c})", f"(num {v})") for r in rows if not r.startswith(f"def {c} ")]
    return sorted(rows)


def pack(source, folder, fn="go", arch="x86_64"):
    """The object of a function: its path, and the audit's report."""
    path, obj = folder / "go.ode", folder / "go.o"
    path.write_text(source, encoding="utf-8")
    return obj, ode_audit.pack_verified(str(path), str(obj), fn_name=fn, target=arch, verifier="both")


class TestFunctionContracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"})
        cls.env.start()
        cls.folder = tempfile.TemporaryDirectory(prefix="ode_chosen_")
        cls.dir = Path(cls.folder.name)

    @classmethod
    def tearDownClass(cls):
        cls.folder.cleanup()
        cls.env.stop()

    def read(self, texts):
        files = [self.dir / f"read-{i}.acc" for i in range(len(texts))]
        for f, t in zip(files, texts): f.write_text(t, encoding="utf-8")
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            return {name: list(pool.map(lambda f: run(exe, "--read", f), files)) for name, exe in VERIFIERS.items()}

    def test_01_both_verifiers_read_what_the_prover_is_given(self):
        repository = [f.read_text(encoding="utf-8") for f in sorted(ROOT.glob("examples/**/*.acc"))]
        repository = [t for t in repository if "\nexecutable {" not in "\n" + t and not accord1.is_accord1(t)]
        self.assertGreater(len(repository), 30)
        written = [test_meaning.Writer(seed, depth).of_a_function() for first, n, depth in ((500000, 900, 1), (600000, 600, 2)) for seed in range(first, first + n)]
        texts = KINDS + repository + written
        want = [lines_of(t) for t in texts]
        kinds = {row.split()[0] for rows in want for row in rows}
        every = {"arg", "returns", "retbelow", "retfrom", "left", "ask", "postfact", "result", "ensures", "needs",
                 "align", "disjoint", "same_or_disjoint", "may_overlap", "hidden", "traceexpr", "resultdep", "stack", "stackbits", "stacklin", "fndecreases", "def"}
        self.assertEqual(kinds, every)
        for name, got in self.read(texts).items():
            for text, rows, (rc, out) in zip(texts, want, got):
                self.assertEqual((rc, sorted(out.splitlines())), (0, rows), f"{name}\n{text}")

    def test_01a_no_second_name_for_a_width(self):
        """`lo`, `hi` and `counter` are names like any other: no reader gives them a meaning, and a definition may have one."""
        texts = [f"contract (x: u64) -> u64 {{ ensures result == {f}(x) stack(0) }}" for f in ("lo", "hi", "counter")]
        own = [f"spec fn {f}(x: u64) -> u64 {{ x / 2 }}\n{t}" for f, t in zip(("lo", "hi", "counter"), texts)]
        for name, got in self.read(texts + own).items():
            for text, (rc, out) in zip(texts + own, got):
                with self.subTest(text, reader=name): self.assertEqual(rc == 0, text in own, out)

    def test_02_what_is_not_read_is_refused(self):
        for name, got in self.read(list(REFUSED.values())).items():
            for what, (rc, out) in zip(REFUSED, got):
                with self.subTest(what, verifier=name):
                    self.assertEqual(rc, 1, out)
                    self.assertIn("refused: ", out)
                    if "long" in what: self.assertRegex(out, "is a number below 2\\^60|exceeds u64")

    def test_02a_both_verifiers_read_the_same(self):
        """And a contract has an ID only if they read it: the tool asks them, and says why not in the names of its author."""
        longest = f"contract (a: [{2 ** 60 - 1}]u64) -> u64 {{ ensures result == a[1] stack(0) }}"
        self.assertEqual([rc for got in self.read([longest]).values() for rc, _ in got], [0, 0])
        texts = [longest, *typed(), *said(SAID, True), *said(OF_PROGRAMS, False)]
        got, ids = self.read(texts), 0
        for text, (lean, _), (rust, _) in zip(texts, got["lean"], got["rust"]):
            with self.subTest(text): self.assertEqual(lean, rust, "one of the two verifiers refuses it")
        for text, (rc, _) in zip(texts, got["lean"]):
            try: canonical = ode_canon.canonicalize(text)["canonical"]
            except ValueError: continue
            unread = ode_audit.unread(canonical)                    # (canonical text says some things in the one way that is read)
            with self.subTest(text): self.assertIn(len(unread), (0,) if rc == 0 else (0, 2))
            ids += not unread
        self.assertGreater(ids, 100)
        path = self.dir / "none.acc"; path.write_text("contract (key: [4]u8, limit: u64) -> u64 { requires key[0] < limit ensures result == limit stack(0) }")
        r_ok = subprocess.run([ROOT / "accord", "id", path], capture_output=True, text=True)
        self.assertEqual(r_ok.returncode, 0, r_ok.stderr)
        for text, why in (("contract (out a: [4]u8) { requires a[0] < 5 ensures a == [0, 0, 0, 0] stack(0) }", "in `requires`, an `out` array holds nothing at entry"),
                          ("contract (limit: nat) -> u64 { ensures result == 1 stack(0) }", "a parameter of a type that is not read: `limit`"),
                          ("contract () -> u64 { ensures result == 1 needs(AVX) stack(0) }", "unknown processor feature `AVX`")):
            path.write_text(text)
            r = subprocess.run([ROOT / "accord", "id", path], capture_output=True, text=True)
            self.assertEqual((r.returncode, r.stdout, r.stderr), (2, "", f"accord: {why}\n"))

    def test_02c_a_number_that_a_caller_gives_is_a_u64(self):
        """A caller who reads `x: u32` declares `uint32_t x`, and his compiler may then leave anything in the upper half of the register. So both
        verifiers refuse it, and the tool says how to write what was meant."""
        narrow, tops = [], {"u8": 256, "u16": 65536, "u32": 2 ** 32, "bool": 2}
        for t, top in tops.items():
            for mark in ("", "vartime "):
                narrow += [(f"{mark}{t}", f"{mark}u64 in 0..{top}"), (f"{mark}{{ y: {t} | {'y' if t == 'bool' else 'y < 1'} }}", f"{mark}{{ y: u64 in 0..{top} | {'y' if t == 'bool' else 'y < 1'} }}")]
                if t != "bool": narrow.append((f"{mark}{t} in 1..=9", f"{mark}u64 in 1..=9"))
        contract = "contract (a: [2]u8, x: {}) -> u8 {{ ensures result == 1 stack(0) }}".format
        for name, got in self.read([contract(t) for t, _ in narrow]).items():
            for (t, _), (rc, out) in zip(narrow, got):
                with self.subTest(t, verifier=name): self.assertEqual((rc, "a number that a caller gives is a `u64`, with a range if it needs one: `x`" in out), (1, True), out)
        for t, wide in narrow:
            source = f'extern "C" fn f(a: [2]u8, x: {t}) -> u8\n    ensures result == 1\n    stack(0)\n{{\n    return 1\n}}\n'
            for read in (lambda: ode_canon.canonicalize(contract(t)), lambda: ode_canon.canonicalize_ode(source, target="arm64")):
                with self.subTest(t), self.assertRaisesRegex(ValueError, "a number that a caller gives is a `u64`: write `" + re.escape(f"x: {wide}`")): read()
        said = [contract(wide) for _, wide in narrow if "| y }" not in wide]
        for name, got in self.read(said).items():
            for text, (rc, out) in zip(said, got):
                with self.subTest(text, verifier=name): self.assertEqual(rc, 0, out)

    def test_02b_a_definition_has_a_name_of_its_own(self):
        for name in sorted(OWN_NAMES):
            with self.subTest(name), self.assertRaisesRegex(Ode2ParseErr, f"line 2: `{name}` is a name of the language"):
                parse_acc(f"const K: u64 = 1\nspec fn {name}(x: u64) -> u64 {{ x }}\n")

    def test_03_nothing_beside_the_contract_says_what_is_verified(self):
        """The proof section says more of the private functions, and nothing of the one that is asked about."""
        for arch in ("x86_64", "arm64"):
            obj, res = pack(PROGRAM, self.dir, arch=arch)
            self.assertEqual(res["verdict"], "shown")
            own, last = res["canonical_acc"], lambda head: head.rindex("fn ")

            def ask(want, what, change=lambda head: head, contract=own):
                """The same code, said to be of this contract, with a change in what its proof section says before the proof."""
                file = File.of(rebound(obj.read_bytes(), res["symbol"], {"symbol": accord_symbol(id_of(contract)), "canonical": contract}))
                head, proof = file.proof.decode().split("for ", 1)
                self.assertEqual(("\nstack " in head[:last(head)], "\nstack " in head[last(head):]), (True, False))
                said = ode_audit.ask(replace(file, proof=(change(head) + "for " + proof).encode()).bytes(), id_of(contract), verifier="both")
                with self.subTest(what, arch=arch): self.assertEqual({n: v["ok"] for n, v in said.items()}, {"lean": want, "rust": want}, said)

            again = "def f0 a0 = (bin * (num 4) (name a0))\n"
            ask(True, "as it is")
            for line in ("stack 64", "stack 0", "below a0 500", "returns (num 0)", "arg a0 number", "keeps", "needs avx2"):
                ask(False, f"the line `{line}` for the function asked about", lambda head: head + line + "\n")
            ask(False, "another name", lambda head: head[:last(head)] + "fn other\n")
            ask(False, "no private function", lambda head: head[last(head):])
            ask(False, "a last function that is another", lambda head: head + "fn empty\nstack 0\n")
            ask(False, "a contract without a function", lambda head: "fn more\narg a0 number\nreturns (num 0)\nstack 0\n" + head)
            ask(True, "a definition that only a private function could use", lambda head: head + "def hd0 x = (name x)\n")
            ask(False, "its definition a second time", lambda head: head + again)
            for before, after in (("4 * a0", "5 * a0"), ("a0 < 500", "a0 < 501"), ("stack(64)", "stack(0)"), ("contract (a0: u64", "contract (a0: u64 in 0..4294967296")):
                self.assertIn(before, own)
                ask(before.startswith("contract"), f"a contract with {after}", contract=own.replace(before, after))
            ask(False, "a definition that only the proof has", lambda head: head + again, own[own.index("contract"):])

    def test_04_a_mistake_in_the_translation_for_the_prover(self):
        """Until this change, both verifiers were given lines that Python made of the chosen contract. A mistake there
        once let a program that returns zero pass for the upper half of a sum (`contract-meaning.md`)."""
        head = 'extern "C" fn go(x: u64, y: u64) -> u32\n    ensures result == u32((x +% y) >> 40)\n    stack(0)\n{\n'
        real = statement.contract_lines

        def mistaken(*args, **kw):
            return ["returns (num 0)" if row.startswith("returns ") else row for row in real(*args, **kw)]

        with mock.patch.object(statement, "contract_lines", mistaken):
            _, res = pack(head + "    return 0\n}\n", self.dir)
        self.assertEqual((res["verdict"], {k: v["ok"] for k, v in res["verifiers"].items()}), ("refused", {"lean": False, "rust": False}))
        obj, res = pack(head + "    let s: u64 = x +% y\n    return u32(s >> 40)\n}\n", self.dir)
        self.assertEqual(res["verdict"], "shown")
        with mock.patch.object(statement, "contract_lines", mistaken):          # (a right program does not need those lines)
            self.assertEqual(ode_audit.audit_binary(str(obj), contract=res["contract_b32"], verifier="both")["verdict"], "shown")

    def test_05_an_instruction_names_registers_of_its_machine(self):
        """AArch64's x18 is none of them: it is the platform's. On macOS a number kept there is lost now and then."""
        moves = 'extern "C" fn go(x: u64) -> u64\n    ensures result == x\n    stack(0)\n{\n    for %s asm {\n        mov %s, %s\n        mov %s, 7\n        mov %s, %s\n        ret\n    }\n}\n'
        for arch, (arg, ret, kept), good, bad in (("x86_64", ("rdi", "rax", "rcx"), "r11", ("x1", "ecx", "r16", "")),
                                                  ("arm64", ("x0", "x0", "x17"), "x16", ("x18", "x31", "w1", "rcx", ""))):
            source = moves % (arch, kept, arg, ret, ret, kept)
            obj, res = pack(source, self.dir, arch=arch)
            self.assertEqual(res["verdict"], "shown", res)
            lines, proof = ode_proof_view.statement_of(str(obj))
            text = "\n".join(lines) + "\n"
            self.assertEqual(text.count("." + kept), 2, text)
            (self.dir / "p").write_text("\n".join(proof) + "\n", encoding="utf-8")
            for other in (kept, good, *bad):
                (self.dir / "s").write_text(text.replace("." + kept, "." + other), encoding="utf-8")
                for name, exe in VERIFIERS.items():
                    rc, out = run(exe, "--statement", self.dir / "s", self.dir / "p")
                    with self.subTest(other, verifier=name, arch=arch):
                        self.assertEqual((rc, out.startswith("shown")), (int(other in bad), other not in bad), out)
        # The object of somebody who does not use this assembler; and what this assembler says.
        raw = obj.read_bytes()
        for r, verdict in ((16, "shown"), (18, "refused")):
            code = raw
            for word in (0xAA0003E0 | 17, 0xAA0003E0 | 17 << 16):                      # mov x17, x0; mov x0, x17
                old, new = (w.to_bytes(4, "little") for w in (word, word + (r - 17) * (1 if word & 31 == 17 else 1 << 16)))
                self.assertEqual(code.count(old), 1)
                code = code.replace(old, new)
            obj.write_bytes(code)
            for verifier in ("lean", "rust"):
                with self.subTest(f"mov x{r}, x0", verifier=verifier):
                    self.assertEqual(ode_audit.audit_binary(str(obj), contract=res["contract_b32"], verifier=verifier)["verdict"], verdict)
        for r in ("x18", "w18"):
            line = source.replace("mov x17, x0", f"mov {r}, {r[0]}0")
            with self.assertRaisesRegex((SystemExit, ValueError), f"line 6: .*`{r}` is the platform's"): pack(line, self.dir, arch="arm64")

    def test_06_clean_design_a_monomorphic_readers(self):
        """Readers emit pure monomorphic ops (`+32`/`>>>32`/`>>32`/`+64`/`-64`, zero `number.of`),
        treat every `[N]u32` as its bytes (`bytes` + `align 4`), drop dead `rotl`/`rotr` builtins, and
        refuse calls to missing definitions in executable contracts."""
        cases = [
            "contract (a: [2]u32, x: u64 in 0..4294967296, y: u64) -> u32 { ensures result == ((a[0] +% u32(x)) >>> 7) +% (u32(x) >> 3) stack(0) }",
            "contract (x: u64, y: u64) -> u64 { ensures result == (x +% y) -% 1 stack(0) }",
            "spec fn rotr(x: u32) -> u32 { x >>> 5 }\ncontract (x: u64 in 0..4294967296) -> u32 { ensures result == rotr(x) stack(0) }",
        ]
        got = self.read(cases)
        for name, outputs in got.items():
            rc0, out0 = outputs[0]
            self.assertEqual(rc0, 0, (name, out0))
            self.assertNotIn("number.of", out0, name)
            self.assertIn("arg a bytes 8", out0, name)
            self.assertIn("align a 4", out0, name)
            self.assertIn("+32", out0, name)
            self.assertIn(">>>32", out0, name)
            self.assertIn(">>32", out0, name)
            rc1, out1 = outputs[1]
            self.assertEqual(rc1, 0, (name, out1))
            self.assertIn("+64", out1, name)
            self.assertIn("-64", out1, name)
            rc2, out2 = outputs[2]
            self.assertEqual(rc2, 0, (name, out2))
            self.assertIn("def rotr x =", out2, name)
        bad_exec = "executable {\n    ensures stdout == unknown_fn(stdin)\n    stack(0)\n}\n"
        for name, outputs in self.read([bad_exec]).items():
            rc, out = outputs[0]
            self.assertNotEqual(rc, 0, (name, out))

    def test_07_r2_failstop_parity_and_fits_u64(self):
        """Round 2 fail-stop parity: non-constant stack subtrahend, `result` parameter name,
        excess parameter arity, non-constant `le_bytes` width on packed arrays, and `u64(...)`
        not eliding `u64(...)` on unchecked `let` or `spec fn` annotations."""
        refused = [
            "contract (n: u64, k: u64) -> u64 { ensures result == n stack(64 + 32 * (n - k)) }",
            "contract (result: u64) -> u64 { ensures result == 0 stack(0) }",
            "contract (a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64, a8: u64) -> u64 { ensures result == a0 stack(0) }",
            "contract (a: []u8, b: []u8, c: []u8, d: []u8, e: u64) -> u64 { ensures result == a.len stack(0) }",
            "contract (a: [2]u64, w: u64) -> u64 { ensures result == le_bytes(w, a)[0] stack(0) }",
        ]
        for name, outputs in self.read(refused).items():
            for src, (rc, out) in zip(refused, outputs):
                with self.subTest(verifier=name, src=src):
                    self.assertNotEqual(rc, 0, f"{name} accepted {src}:\n{out}")
        # Unchecked `let v: u64 = a + b` and `spec fn f(...) -> u64 { a + b }` must still lower `u64(...)` to a remainder.
        wrap_cases = [
            "spec fn f(a: u64, b: u64) -> u64 { let v: u64 = a + b\n u64(v) }\ncontract (a: u64, b: u64) -> u64 { ensures result == f(a, b) stack(0) }",
            "spec fn g(a: u64, b: u64) -> u64 { a + b }\ncontract (a: u64, b: u64) -> u64 { ensures result == u64(g(a, b)) stack(0) }",
        ]
        for name, outputs in self.read(wrap_cases).items():
            for src, (rc, out) in zip(wrap_cases, outputs):
                with self.subTest(verifier=name, src=src):
                    self.assertEqual(rc, 0, (name, out))
                    self.assertIn(" (num 18446744073709551616))", out, (name, out))


if __name__ == "__main__":
    unittest.main()
