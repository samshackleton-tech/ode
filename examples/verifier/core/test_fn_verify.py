#!/usr/bin/env python3
"""`./ode-verify`, for both machines: what it has to refuse, what it has to show, and whether what it shows is so.

    python3 examples/verifier/core/test_fn_verify.py
"""
import concurrent.futures
import ctypes
import operator
import platform
import random
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1])]
import build_ode_verify as build  # noqa: E402
import fn_cases  # noqa: E402
import fuzz_fn_verify as fuzz  # noqa: E402
from fn_cases import A, Fn, X, calling, loop, number, of  # noqa: E402
from fn_emulate import KEPT, PASSED, REGISTERS, fault  # noqa: E402
from fn_objects import HOST, Runner, Verifier, asked, assemble, contract, link, name_of, proof, said, write_object  # noqa: E402
import make_lean  # noqa: E402
import receipt  # noqa: E402
import delivered
import ode_audit  # noqa: E402
from by_hash import by_hash  # noqa: E402

COUNT = """extern "C" fn count(n: vartime u64 in 0..100) -> vartime u64
    ensures result == n
    stack(0)
{
    var k: vartime u64 := 0
    for i in 0..n
        invariant k == i
    {
        k := k + 1
    }
    return k
}
"""
BRANCH = """extern "C" fn f(x: vartime u64 in 0..100, y: vartime u64 in 0..50) -> vartime u64
    ensures result == 42
    stack(0)
{
    WHERE
    return 42
}
"""
# It holds more numbers at once than there are registers that it may change, so it saves some.
MANY = BRANCH.replace("in 0..100, y: vartime u64 in 0..50", "in 0..10").replace("stack(0)", "stack(48)").replace("WHERE", "\n    ".join((
    "let v0: vartime u64 = x + 1", *(f"let v{k}: vartime u64 = v{k - 1} + x" for k in range(1, 12)),
    "let t0: vartime u64 = v0 + v1", *(f"let t{k}: vartime u64 = t{k - 1} + v{k + 1}" for k in range(1, 11)), "if t10 >= 4000 { return 99 }")))
# Functions as `ode pack` makes them: source, what they return for which arguments.
MADE = {
    "a number": ('spec fn eight() -> u64 { 3 + 5 }\n\nextern "C" fn f() -> vartime u64 in 0..100\n    ensures result == eight()\n    stack(0)\n{\n    return 8\n}\n', 8, ()),
    "a parameter": ('extern "C" fn f(x: u64, y: u64) -> u64\n    ensures result == y\n    stack(0)\n{\n    return y\n}\n', 7, (5, 7)),
    "a branch on a parameter": (BRANCH.replace("WHERE", "if x >= 200 { return 99 }"), 42, (99, 49)),
    "a branch on a sum": (BRANCH.replace("WHERE", "let z: vartime u64 = x + 5\n    if z >= 105 { return 99 }"), 42, (99, 49)),
    "a branch on a sum of two": (BRANCH.replace("WHERE", "let z: vartime u64 = x + y\n    if z >= 149 { return 99 }"), 42, (99, 49)),
    "a sum that is no less than its part": (BRANCH.replace("WHERE", "let z: vartime u64 = x + y\n    if z < x { return 99 }"), 42, (99, 49)),
    "a difference": (BRANCH.replace("WHERE", "if x < y { return 42 }\n    let z: vartime u64 = x - y\n    if z > x { return 99 }"), 42, (99, 49)),
    "a difference that is no less than some number": (BRANCH.replace("WHERE", "if x < 60 { return 42 }\n    let z: vartime u64 = x - y\n    if z < 11 { return 99 }"), 42, (60, 49)),
    "twelve numbers at once": (MANY, 42, (9,)),
    "a loop": (COUNT, 9, (9,)),
}

README = (HERE / "README.md").read_text()
ALICE, BOB = re.findall(r"```ode\n(.*?)```", README, re.DOTALL)
MADE["the README's example"] = (ALICE, 42, (99,))

# Functions that call the README's example by its contract.
CALLER = 'extern "C" fn answer = "answer.acc"\nextern "C" fn f(x: vartime u64 in 0..50, y: vartime u64 in 0..50) -> vartime u64\n    ensures result == {}\n    stack(48)\n{{\n    {}\n}}\n'
CALLERS = {
    "the README's caller": (BOB, 42, (49,)),
    "a call on each of two paths": (CALLER.format(42, "if x < y {\n        let a: vartime u64 = answer(x)\n        return a\n    }\n    let b: vartime u64 = answer(x - y)\n    return b"), 42, (49, 1)),
    "two calls": (CALLER.format(84, "let a: vartime u64 = answer(x)\n    let b: vartime u64 = answer(y)\n    return a + b"), 84, (1, 2)),
    "a parameter that is kept over a call": (CALLER.format("y", "let a: vartime u64 = answer(x)\n    return y"), 7, (5, 7)),
    "a call in every round of a loop": (CALLER.format("y", "var k: vartime u64 := 0\n    for i in 0..y\n        invariant k == i\n    {\n        let a: vartime u64 = answer(x)\n        k := k + 1\n    }\n    return k"), 7, (5, 7)),
    "what the last round's call returned": (CALLER.format(42, "var k: vartime u64 := 42\n    for i in 0..y\n        invariant k == 42\n    {\n        k := answer(x)\n    }\n    return k"), 42, (5, 7)),
    "a call with what another returned": (CALLER.format(42, "let a: vartime u64 = answer(x)\n    let b: vartime u64 = answer(a)\n    if b > a { return 7 }\n    return b"), 42, (3, 4)),
}


def make(job):
    """In a process of its own: `ode_verify` for a machine, and the functions of `MADE` and `CALLERS`."""
    arch, folder = job
    folder = folder / arch
    folder.mkdir()
    packed = build.pack(arch, folder / "ode_verify.o")
    made = {}
    for what, (source, says, args) in (MADE | CALLERS).items():
        src, out = folder / "made.ode", folder / "made.o"
        src.write_text(by_hash(folder, source))
        r = ode_audit.pack_verified(str(src), str(out), target=arch, verifier="both")
        if not ode_audit.holds(r): raise AssertionError(f"{arch}, {what}: {r['errors']}")
        obj = out.read_bytes()
        code, acc, prf, *calls = (s["body"] for s in parts(obj, (".text", ".accord", ".accord.proof") + (".rela.text",) * (what in CALLERS)))
        made[what] = Fn(arch, code, acc, says, args, prf, *calls, file=obj)
        if source == ALICE: (folder / "answer.acc").write_bytes(acc)
    alice = made["the README's example"]
    for what in CALLERS: made[what].alice = alice
    return packed, made


def parts(obj, names):
    return [delivered.parse_elf64(obj)["by_name"][n][0] for n in names]


def wrong(f, runner=None, seeds=8):
    """What is wrong with the code of `f`, by the instruction tables and, if it is code for this processor, by running it too."""
    found = (fault(random.Random(s), f.arch, f.linked, *fuzz.terms(f), runner if f.arch == HOST else None) for s in range(seeds))
    return next((x for x in found if x), None)


class OdeVerify(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="ode_fn_verify_")
        cls.dir = Path(cls.tmp.name)
        with concurrent.futures.ProcessPoolExecutor(2) as p: cls.packed, made = zip(*p.map(make, [(X, cls.dir), (A, cls.dir)]))
        cls.made = {(f.arch, what): f for fs in made for what, f in fs.items()}
        cls.runner = Runner(cls.dir)
        cls.verdict = Verifier(cls.runner, cls.packed[(X, A).index(HOST)][0])

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_one_contract_for_both_machines(self):
        self.assertEqual(self.packed[0][1], self.packed[1][1])
        self.assertIn(self.packed[0][1], README)
        for arch in (X, A):
            alice, bob = self.made[arch, "the README's example"], self.made[arch, "the README's caller"]
            self.assertIn(f"(echo {alice.want}; cat answer.o)", README)
            self.assertIn(f"(echo {bob.want} {alice.want}; cat answer.acc bob.o)", README)

    def test_pairs(self):
        """Of each pair of `fn_cases.py` one is refused, for good reason, and the other is shown, and rightly."""
        for c in fn_cases.cases():
            for f, honest in ((c.bad, False), (c.good, True)):
                with self.subTest(case=c.tag, what=c.what, arch=c.arch, honest=honest):
                    self.assertEqual(self.verdict(f.obj, f.want, f.called) == 0, honest)
                    if f.alice: self.assertEqual(self.verdict(f.alice.obj, f.alice.want), 0)
                    self.assertEqual(wrong(f) is None, honest)
                    if f.arch == HOST and (honest or c.seen): self.assertEqual(self.runner.call(f.linked, f.args) == f.says, honest)

    def test_functions_that_ode_makes(self):
        for (arch, what), f in self.made.items():
            with self.subTest(what, arch=arch):
                self.assertEqual(f.obj, f.file)                         # what these tests write is what `pack` writes
                self.assertEqual(self.verdict(f.obj, f.want, f.called), 0)
                self.assertIsNone(wrong(f, self.runner))

    def test_every_bit_of_the_code(self):
        """With one bit of its code changed, an object is refused, or its function still keeps its contract."""
        shown = 0
        for f in [*self.made.values(), *(c.good for c in fn_cases.cases())]:
            for bit in range(8 * len(f.code)):
                code = bytearray(f.code)
                code[bit // 8] ^= 1 << bit % 8
                g = Fn(f.arch, bytes(code), f.acc, f.says, f.args, f.prf, f.relocs, f.alice)
                if self.verdict(g.obj, g.want, g.called): continue
                shown += 1
                with self.subTest(arch=f.arch, contract=f.acc.decode(), code=code.hex()): self.assertIsNone(wrong(g, seeds=1))
        self.assertGreater(shown, 100)

    def test_every_byte_of_the_rest(self):
        """An object is refused if anything but its code and its proof is changed: there is one file for given parts."""
        pairs = {(c.tag, c.arch): c.good for c in fn_cases.cases()}
        for f in (pairs["AH0", X], pairs["G", A], pairs["P", X], pairs["C", A]):       # the third calls twice
            obj = f.obj
            free = {i for s in parts(obj, (".text", ".accord.proof")) for i in range(s["offset"], s["offset"] + s["size"])}
            for i in set(range(len(obj))) - free:
                for bit in range(8):
                    if not self.verdict(obj[:i] + bytes([obj[i] ^ 1 << bit]) + obj[i + 1:], f.want, f.called): self.fail(f"{f.arch}: bit {bit} of byte {i} is free")
            for other in (b"", obj[:-1], obj[:-64], obj + b"\0", obj + bytes(64), b"\0" + obj, obj[:100], obj + obj): self.assertNotEqual(self.verdict(other, f.want, f.called), 0)
            self.assertNotEqual(self.verdict(obj, f.want[:-1] + "x", f.called), 0)
            if f.alice:
                self.assertNotEqual(self.verdict(obj, f.want), 0)       # what it calls is not said, or is another
                self.assertNotEqual(self.verdict(obj, f.want, f.acc), 0)
            else: self.assertNotEqual(self.verdict(obj, f.want, f.acc), 0)

    def test_the_first_line_says_what_is_asked(self):
        """The answer is about the contracts that the line names. What follows may be anybody's, and adds none to them."""
        for arch in (X, A):
            bob, alice = self.made[arch, "the README's caller"], self.made[arch, "the README's example"]
            text, line = bob.called, lambda *names: " ".join(names).encode() + b"\n"
            self.assertEqual(self.verdict.answer(line(bob.want, alice.want) + text + bob.obj), 0)
            self.assertEqual(self.verdict.answer(line(alice.want) + alice.obj), 0)
            for what, read in {
                "a contract that nobody named, in front of the object": line(bob.want) + text + bob.obj,
                "a contract that nobody named, and no text": line(bob.want) + bob.obj,
                "a contract without its text": line(bob.want, alice.want) + bob.obj,
                "the hash of no text": line(alice.want, name_of(b"")) + alice.obj,
                "a text that is not of the contract named": line(bob.want, bob.want) + text + bob.obj,
                "a text and something more": line(bob.want, alice.want) + text + b"\n" + bob.obj,
                "a contract that the object does not require": line(alice.want, alice.want) + text + alice.obj,
                "a third name": line(bob.want, alice.want, alice.want) + text + bob.obj,
                "two spaces": line(bob.want, "", alice.want) + text + bob.obj,
                "no space between the names": f"{bob.want},{alice.want}\n".encode() + text + bob.obj,
                "no end of the line": f"{bob.want} {alice.want} ".encode() + text + bob.obj,
                "a line and nothing else": line(bob.want, alice.want),
                "a line and one byte": line(bob.want, alice.want) + b"\x7f",
            }.items():
                with self.subTest(what, arch=arch): self.assertNotEqual(self.verdict.answer(read), 0)

    def test_what_a_proof_says_of_a_loop(self):
        """It is only tried: whatever it says, a loop that does not do as its contract says is refused."""
        rng, names = random.Random(1), ("r8", "r9", "r10", "r11")
        side = lambda: rng.choice(("(num 0)", "(num 1)", "(num 7)", "(num 42)", "(num 100)", "(name a0)", "(name a1)", *(f"(name {n})" for n in names)))
        line = lambda: rng.choice((f"name {rng.choice(names)} x", f"fact (bin {rng.choice(('==', '<', '<=', '>', '>='))} {side()} {side()})", f"decreases (bin - {side()} {side()})", f"keep {' '.join(rng.sample(REGISTERS[X], rng.randrange(9)))}"))
        for c in fn_cases.loops():
            shown = 0
            for _ in range(2000):
                lines = [x for x in c.good.prf.decode().splitlines()[1:] if rng.random() < 0.9] + [line() for _ in range(rng.randrange(4))]
                shown += not self.verdict(write_object(c.arch, c.good.code, c.good.acc, proof(*lines)), c.good.want)
                lines[0] = c.bad.prf.decode().splitlines()[1]           # where its loop starts
                if not self.verdict(write_object(c.arch, c.bad.code, c.bad.acc, proof(*lines)), c.bad.want): self.fail(f"{c.tag}, {c.what}: shown by {lines}")
            self.assertGreater(shown, 100, c.tag)

    def test_what_is_no_register_in_a_proof(self):
        """It is passed over, however large its number is, and so is a fifth variable."""
        for f in (c.good for c in fn_cases.cases() if c.tag == "CD" or c.what == "a loop that never ends"):
            x = "x" if f.arch == A else "r"
            for more in (f"keep {x}31 {x}32 {x}33 {x}1000 {x}4000000 {x}4294967294 {x}99999999999 sp foo", f"name {x}1000 a", f"name {x}4294967294 a", f"fact (bin < (name {x}1000) (num 0))", *["name foo a", f"name {x}9 a"] * (f.arch == X), "keep"):
                self.assertEqual(self.verdict(write_object(f.arch, f.code, f.acc, f.prf + more.encode() + b"\n", f.called or None, f.relocs), f.want, f.called), 0, more)
            many = f.prf + b"name r9 a\nname x9 a\n" * 2000
            self.assertEqual(self.verdict(write_object(f.arch, f.code, f.acc, many, f.called or None, f.relocs), f.want, f.called), 0)

    def test_what_a_proof_can_say(self):
        """Each register can be a variable of the loop, and a fact can have each relation, and a number."""
        def counts(arch, r, fact, ask, *also):
            """r := 5; while r < limit { r := r + 1 }; if ask { return 9 }; return 8. `also`: a register, 7 before the loop and set to 7 in it."""
            arm, result = arch == A, REGISTERS[arch][0]
            k = int(r != PASSED[arch][1])                               # the limit is another register than r
            jump = lambda how: {"below": ("jb", "b_lo"), "not below": ("jae", "b_hs"), "not equal": ("jne", "b_ne"), "always": ("jmp", "b")}[how][arm]
            save, back = ([], []) if r not in (*KEPT[arch], "x30") else (["sub sp, sp, 16", f"str {r}, [sp]"], [f"ldr {r}, [sp]", "add sp, sp, 16"]) if arm else ([f"push {r}"], [f"pop {r}"])
            start = [*save, *(f"mov {n}, 7" for n in also), f"mov {r}, 5"]
            code = assemble(arch, *start, "head:", f"cmp {r}, {PASSED[arch][k]}", f"{jump('not below')} out", *(f"mov {n}, 7" for n in also), f"add {r}, {r}, 1" if arm else f"add {r}, 1", f"{jump('always')} head",
                            "out:", ask[0], f"{jump(ask[1])} other", *back, f"mov {result}, 8", "ret", "other:", *back, f"mov {result}, 9", "ret")
            prf = loop(arch, len(assemble(arch, *start)), (r, *also), fact, less=f"(name a{k}) (name {r})")
            return Fn(arch, code, contract("f0()", "a0: vartime u64 in 0..20, a1: vartime u64 in 0..20", stack=16 if save else 0, value=8), 8, (12, 13), prf)
        for arch in (X, A):
            r, other = fuzz.FREE[arch][:2]
            tries = [counts(arch, n, f"<= (num 5) (name {n})", (f"cmp {n}, 5", "below")) for n in REGISTERS[arch] if n not in ("rsp", "x18")]
            tries += [counts(arch, r, fact, (f"cmp {r}, 5", "below")) for fact in (f"< (num 4) (name {r})", f">= (name {r}) (num 5)", f"> (name {r}) (num 4)")]
            tries.append(counts(arch, r, f"== (name {other}) (num 7)", (f"cmp {other}, 7", "not equal"), other))
            for f in tries:
                with self.subTest(arch=arch, proof=f.prf.decode()):
                    self.assertEqual(self.verdict(f.obj, f.want), 0)
                    self.assertIsNone(wrong(f))
                    f.prf = re.sub(rb"fact .*\n", b"", f.prf)           # without its fact it is refused
                    self.assertEqual(self.verdict(f.obj, f.want), 27)

    def test_limits(self):
        """What is too large is refused, and what is just not is not."""
        eight = number(X, 8, "mov rax, 8", "ret")
        asks = lambda *lines: of(X, 8, "a0: vartime u64", (), "mov rax, 8", *lines, "out:", "ret")
        for what, build, *found in (
                ("instructions, or bytes", lambda n: number(X, 8, "mov rax, 8", *["nop"] * n, "ret"), (238, 0), (239, 3), (952, 3), (953, 1)),
                ("parameters", lambda n: of(X, 8, ", ".join(f"a{k}: u64" for k in range(n)), (), "mov rax, 8", "ret"), (4, 0), (5, 2)),
                ("slots of stack", lambda n: number(X, 8, "mov rax, 8", *["push rax"] * n, *["pop rcx"] * n, "ret", stack=1000), (32, 0), (33, 19)),
                ("slots of stack at once", lambda n: number(X, 8, "mov rax, 8", f"sub rsp, {8 * n}", f"add rsp, {8 * n}", "ret", stack=1000), (32, 0), (33, 3)),
                ("slots of stack after 16 others", lambda n: number(X, 8, "mov rax, 8", "sub rsp, 128", f"sub rsp, {8 * n}", f"add rsp, {8 * n}", "add rsp, 128", "ret", stack=1000), (16, 0), (17, 19)),
                ("facts before the one that is needed", lambda n: of(X, 8, "a0: vartime u64 in 0..5, a1: vartime u64", (), "mov rax, 8", *(x for k in range(n) for x in ("cmp rdi, 9", f"jae on{k}", f"on{k}:")),
                                                                     "cmp rsi, 5", "jae out", "cmp rsi, 5", "jb out", "mov rax, 9", "out:", "ret"), (45, 0), (46, 27)),
                ("symbols: each call makes twenty-five", lambda n: calling(X, 8, eight, "sub rsp, 8", *["call"] * n, "add rsp, 8", "ret"), (39, 0), (40, 22)),
                ("paths put aside", lambda n: asks(*(x for k in range(n) for x in (f"cmp rdi, {k + 1}", "jb out"))), (5, 0), (6, 24)),
                ("steps on all paths", lambda n: asks("cmp rdi, 1", "jb half", *["nop"] * n, "half:", *["nop"] * 100), (49, 0), (50, 24))):
            for n, says in found:
                f = build(n)
                self.assertEqual(self.verdict(f.obj, f.want, f.called), says, f"{n} {what}")

    def test_each_condition(self):
        """A choice by each condition, of 5 and a number below it, the same or above it: what it gives is shown, and nothing else."""
        for arch, conditions, code in ((X, ("e", "ne", "b", "ae", "a", "be"), "mov r8, 5; mov rax, 7; mov rdx, 42; cmp r8, {}; cmov{} rax, rdx; ret"),
                                       (A, ("eq", "ne", "lo", "hs", "hi", "ls"), "mov x8, 5; mov x0, 7; mov x2, 42; cmp x8, {}; csel x0, x2, x0, {}; ret")):
            for condition, holds in zip(conditions, (operator.eq, operator.ne, operator.lt, operator.ge, operator.gt, operator.le)):
                for n in (4, 5, 6):
                    for says in (7, 42):
                        f = number(arch, says, *code.format(n, condition).split("; "))
                        self.assertEqual(self.verdict(f.obj, f.want) == 0, says == (42 if holds(5, n) else 7), f"{arch} {condition} {n} {says}")

    def test_the_calls_are_those_of_the_table(self):
        """A function that names another calls it, and the table of its calls has nothing else."""
        eight = number(X, 8, "mov rax, 8", "ret")
        f = calling(X, 8, eight, "sub rsp, 8", "call", "add rsp, 8", "ret")
        rela = parts(f.obj, (".rela.text",))[0]["body"]
        for more, says in ((b"", 0), (rela, 1), *((bytes(n), 1) for n in range(1, 30)), *((rela[:n], 1) for n in range(1, 24))):
            self.assertEqual(self.verdict(write_object(X, f.code, f.acc, called=f.called, relocs=rela + more), f.want, f.called), says, more)
        self.assertEqual(self.verdict(write_object(X, eight.code, eight.acc, called=eight.acc), eight.want, eight.acc), 1)

    def test_contracts_that_say_more(self):
        """A contract that says something which is not checked is not shown to be kept, and is not relied on for a call."""
        code, plain = assemble(X, "mov rax, 8", "ret"), contract("8", "a0: vartime u64")
        bob = calling(X, 8, Fn(X, code, plain, 8), "sub rsp, 8", "mov rdi, 1", "call", "add rsp, 8", "ret")
        self.assertEqual(self.verdict(write_object(X, code, plain), name_of(plain)), 0)
        self.assertEqual(self.verdict(bob.obj, bob.want, plain), 0)
        for of, says in (("u64", 0), ("nat", 0), ("u64 in 0..9", 2)):   # a definition has a type and no range
            acc = f"spec fn f0() -> {of}\n{{\n    8\n}}\n\n".encode() + plain.replace(b"== 8", b"== f0()")
            self.assertEqual(self.verdict(write_object(X, code, acc), name_of(acc)), says, acc.decode())
        clause = b"    ensures result == 8\n"
        for old, new in ((clause, clause + b"    ensures result == 9\n"), (clause, clause + b"    needs(avx)\n"), (clause, b"    requires a0 < 5\n" + clause), (clause, b""), (b"result == 8", b"result <= 8"),
                         (b"stack(0)", b"stack(0)\n    stack(8)"), (b"    stack(0)\n", b""), (b"-> vartime u64", b"-> vartime u64 in 9..20"), (b"-> vartime u64", b"-> vartime u32"), (b"-> vartime u64", b""),
                         (b"a0: vartime u64", b"mut a0: [8]vartime u8"), (b"a0: vartime u64", b"a0: vartime u64, a0: vartime u64, a2: bool"), (b"== 8", b"== 2 * 4"), (b"== 8", b"== a1"), (b"== 8", b"== 8 + f0()"), (b"== 8", b"== 7 + 18446744073709551617"), (b"}\n", b"}\n}\n"), (b"}\n", b"")):
            acc = plain.replace(old, new)
            self.assertNotEqual(acc, plain)
            self.assertEqual(self.verdict(write_object(X, code, acc), name_of(acc)), 2, acc.decode())
            self.assertEqual(self.verdict(write_object(X, bob.code, bob.acc, called=acc, relocs=bob.relocs), bob.want, acc), 2, acc.decode())

    @unittest.skipUnless(platform.system() == "Linux", "needs a linker for ELF objects")
    def test_linked_by_a_linker(self):
        """Two objects, each shown by itself, in one library that the system's linker makes."""
        done = 0
        for k, f in enumerate(c.good for c in fn_cases.cases() if c.arch == HOST and c.good.alice):
            files = [self.dir / f"{who}{k}.o" for who in ("bob", "alice")]
            for file, g in zip(files, (f, f.alice)): file.write_bytes(g.obj)
            so = self.dir / f"both{k}.so"
            subprocess.run(["cc", "-shared", "-o", str(so), *map(str, files)], check=True)
            fn = getattr(ctypes.CDLL(str(so)), "accord_" + f.want)
            fn.restype, fn.argtypes = ctypes.c_uint64, [ctypes.c_uint64] * len(f.args)
            self.assertEqual(fn(*f.args), f.says)
            done += 1
        self.assertGreaterEqual(done, 3)

    def test_search(self):
        """A search for an object that is wrong and yet shown finds none; and where a reason to refuse is overlooked, it finds one."""
        faults, count, _ = fuzz.search(self.verdict, 1, tries=12000, runner=self.runner)
        self.assertEqual([fuzz.describe(*f) for f in faults], [])
        for kind in fuzz.KINDS: self.assertGreater(count[f"a new {kind}: shown"], 50, count)
        for why, tries in ((18, 6000), (19, 6000), (20, 6000), (21, 6000), (23, 6000), (25, 6000), (27, 6000), (29, 6000), (30, 6000)):
            blind = lambda *asked: (lambda v: 0 if v == why else v)(self.verdict(*asked))
            faults, _, k = fuzz.search(blind, 1, tries=tries)
            self.assertTrue(faults, f"nothing found in {k} tries when reason {why} is overlooked")

    def test_program(self):
        """As a program that reads standard input, for both machines; run on this one. `lean/Program.lean` says what its contract means, and of no other."""
        programs = {arch: self.dir / f"ode-verify.{arch}" for arch in (X, A)}
        for (arch, exe), (packed, _) in zip(programs.items(), self.packed):
            r = build.link(arch, packed, exe)
            self.assertEqual(r["verdict"], "shown", r["errors"])
            self.assertIn(r["contract_b32"], README)
            if platform.system() != "Linux" or arch != HOST: continue
            ask = lambda given: subprocess.run([str(exe)], input=given, capture_output=True)
            for c in fn_cases.cases():
                for f in (c.bad, c.good):
                    r = ask(asked(f.obj, f.want, f.called))
                    self.assertEqual((r.returncode, said(r.stdout)), (0, self.verdict(f.obj, f.want, f.called)))
            for given in (b"", b"\n", f.want.encode(), f.want.encode() + b"\n", f.want.encode() + f.obj, f.want.encode() + b" " + f.obj, f.obj): self.assertEqual(ask(given).stdout, b"0 01\n")
            self.assertEqual(ask(bytes(1048576)).stdout, b"0 01\n")
            r = ask(bytes(1048577))
            self.assertEqual((r.returncode, r.stdout), (1, b""))
        make_lean.write()
        meaning, data = HERE / "lean/Program.lean", programs[X].read_bytes()
        self.assertEqual([of["means"] for of in receipt.receive(meaning, name_of(delivered.contract_of(data)), *programs.values())], [["OdeVerify.receive"]] * 2)
        self.assertEqual(receipt.controls(meaning, data), delivered.contract_of(data).count(b"spec fn ") + 3)


if __name__ == "__main__":
    unittest.main(verbosity=2)
