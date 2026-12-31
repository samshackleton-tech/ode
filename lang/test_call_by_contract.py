"""A function that is called by its contract: `extern "C" fn NAME = "HASH"`.

Bob writes, proves and delivers a caller of a function that nobody has written. `accord verify --requires` says that it keeps its
contract if the functions that it calls keep theirs. When Alice's function is there, `accord link` makes one object of both,
which is audited like any other.
"""
import base64
from concurrent.futures import ThreadPoolExecutor
import contextlib
import ctypes
from dataclasses import dataclass, replace
import io
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
import struct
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

import delivered
import ode_audit
import ode_canon
import ode_link
import ode_tool
import ode_unified
import prove
import statement
import test_meaning
from by_hash import by_hash
from delivered import File, Function
from ode_canon import blake3_b32 as id_of

ARCHES = ("x86_64", "arm64")
VERIFIERS = {"lean": ROOT / "proof-core/.lake/build/bin/accord-verify-lean",
             "rust": ROOT / "proof-core/verify2-rs/target/release/accord-verify-rust"}

SPEC = """\
spec fn double(x: u64) -> nat { x + x }
spec fn high(k: u64) -> u64 { k / 8 }
spec fn at(x: u64, i: nat) -> u8 { u8((x + i) % 256) }
spec fn nothing(n: nat) -> nat
    decreases n
{
    if n == 0 { 0 } else { nothing(n - 1) }
}
"""

ANSWER = """\
extern "C" fn answer(x: vartime u64 in 0..100) -> vartime u64
    ensures result == 42
    stack(0)
{
    return 42
}
"""

OTHER_ANSWER = """\
extern "C" fn anything(n: vartime u64 in 0..100) -> vartime u64
    ensures result == 42
    stack(0)
{
    if n > 7 { return 42 }
    return 6 * 7
}
"""

TWICE = """\
use s = "spec.ode"
extern "C" fn twice(n: vartime u64 in 0..1000) -> vartime u64 in 0..2000
    ensures result == s.double(n)
    stack(0)
{
    return n + n
}
"""

STEP_SPEC = """\
const LAST: u64 = 9
spec fn first() -> u64 { 3 }
spec fn next(x: u64) -> nat { x + first() }
spec fn far(x: u64) -> nat { next(x) + LAST }
"""

STEPS = """\
use s = "step_spec.ode"
extern "C" fn steps(x: vartime u64 in 0..100) -> vartime u64 in 0..200
    ensures result == s.far(x)
    stack(0)
{
    return x + 12
}
"""

WALKS = """\
use s = "step_spec.ode"
extern "C" fn steps = "steps.acc"
extern "C" fn walks(x: vartime u64 in 0..50) -> vartime u64
    ensures result == s.far(x)
    stack(16)
{
    let a: vartime u64 = steps(x)
    return a
}
"""

# These use a definition where the trace may show it, for bytes that they write, and in a fact that no one sees from the definition.
SHOWS = """\
use s = "spec.ode"
extern "C" fn shows(k: u64 in 0..100) -> u64
    ensures result == 7
    reveal s.high(k)
    stack(0)
{
    if k >> 3 == 0 { return 7 }
    return 3 + 4
}
"""

FILL = """\
use s = "spec.ode"
extern "C" fn fill(out a: [8]u8, x: u64)
    ensures a == [s.at(x, i) for i in 0..8]
    stack(0)
{
    for i in 0..8
        invariant a[0..i] == [s.at(x, j) for j in 0..i]
    {
        a[i] := x +% i
    }
}
"""

FACT = """\
use s = "spec.ode"
extern "C" fn fact(n: vartime u64 in 0..100) -> vartime u64
    ensures result == 1, s.nothing(n) == 0
    stack(0)
{
    var k: vartime u64 := 0
    for i in 0..n
        invariant s.nothing(i) == 0, k == i
    {
        k := k + 1
    }
    return 1
}
"""

# Nothing says which way the test in what these promise goes, there or where they are called.
LOW = """\
extern "C" fn low(x: u64, k: [2]u32) -> bool
    ensures result == (x & 7 == u64(k[1]))
    stack(0)
{
    return x & 7 == u64(k[1])
}
"""

EITHER = """\
extern "C" fn either(x: vartime u64) -> vartime u64
    ensures result == if x & 7 == 0 { x } else { 2 }
    stack(0)
{
    if x & 7 == 0 { return x }
    return 2
}
"""
HERS = {"answer": ANSWER, "twice": TWICE, "shows": SHOWS, "fill": FILL, "fact": FACT, "low": LOW, "either": EITHER}

BOB = """\
extern "C" fn answer = "answer.acc"

extern "C" fn bob(x: vartime u64 in 0..50) -> vartime u64
    ensures result == 42
    stack(16)
{
    let y: vartime u64 = answer(x)
    return y
}
"""

NEXT = """\
use d = "spec.ode"
extern "C" fn twice = "twice.acc"

extern "C" fn next(x: vartime u64 in 0..500) -> vartime u64
    ensures result == d.double(x) + 1
    stack(32)
{
    let y: vartime u64 = twice(x)
    return y + 1
}
"""

# The definition stands only in the contract of a private function, and the two functions are called there.
HELPED = """\
use d = "spec.ode"
extern "C" fn twice = "twice.acc"
extern "C" fn answer = "answer.acc"

fn help(x: vartime u64 in 0..100) -> vartime u64
    ensures result == d.double(x) + 42
{
    let a: vartime u64 = twice(x)
    let b: vartime u64 = answer(x)
    return a + b
}

extern "C" fn all(x: vartime u64 in 0..50) -> vartime u64
    ensures result == 2 * d.double(x) + 84
    stack(64)
{
    let a: vartime u64 = help(x)
    let b: vartime u64 = help(x)
    return a + b
}
"""

# In his contract another definition comes first, so hers have other names there than in hers.
USES = {"low": """\
extern "C" fn low = "low.acc"

extern "C" fn f(k: [2]u32, y: u64) -> bool
    ensures result == (y & 7 == u64(k[1]))
    stack(16)
{
    return low(y, k)
}
""", "either": """\
extern "C" fn either = "either.acc"
spec fn of(x: u64) -> u64 { if x & 7 == 0 { x } else { 2 } }

extern "C" fn f(x: vartime u64) -> vartime u64
    ensures result == if of(x) == 2 { 5 } else { 6 }
    stack(32)
{
    let y: vartime u64 = either(x)
    if y == 2 { return 5 }
    return 6
}
""", "shows": """\
use s = "spec.ode"
extern "C" fn shows = "shows.acc"
spec fn seven(k: u64) -> u64 { 7 + 0 * k }

extern "C" fn f(k: u64 in 0..100) -> u64
    ensures result == seven(k)
    reveal s.high(k)
    stack(32)
{
    let y: u64 = shows(k)
    return y
}
""", "fill": """\
use s = "spec.ode"
extern "C" fn fill = "fill.acc"

extern "C" fn f(out b: [4]u8, out a: [8]u8, x: u64)
    ensures b == [9 for i in 0..4], a == [s.at(x, i) for i in 0..8]
    stack(32)
{
    fill(out a, x)
    b[0] := 9
    b[1] := 9
    b[2] := 9
    b[3] := 9
}
""", "fact": """\
use s = "spec.ode"
extern "C" fn fact = "fact.acc"
spec fn same(n: nat) -> nat { n }

extern "C" fn f(n: vartime u64 in 0..100) -> vartime u64
    ensures result == same(s.nothing(n))
    stack(32)
{
    let y: vartime u64 = fact(n)
    return y - 1
}
"""}

# What her definition is, Bob's contract does not say; that it is one function is enough.
SAME = """\
extern "C" fn twice = "twice.acc"

extern "C" fn same(x: vartime u64 in 0..500) -> vartime u64
    ensures result == 5
    stack(32)
{
    let a: vartime u64 = twice(x)
    let b: vartime u64 = twice(x)
    if a != b { return 7 }
    return 5
}
"""

# What the loop says of `dst` has a definition of its own, which stands in no contract.
LOOP = """\
extern "C" fn answer = "answer.acc"
const N: u64 = 8
spec fn half(d: [8]u8, i: nat) -> u8 { d[i] / 2 }

extern "C" fn halves(out dst: [8]u8, d: [8]u8)
    ensures dst == [half(d, i) for i in 0..N]
    stack(32)
{
    let a: vartime u64 = answer(7)
    for i in 0..N
        invariant dst[0..i] == [half(d, j) for j in 0..i], a == 42
    {
        dst[i] := d[i] >> 1
    }
}
"""

def name_of(text):
    """The function that keeps the contract in this text is linked under this name."""
    return ode_canon.accord_symbol(id_of(text))


RUNS = sys.platform == "linux" and platform.machine() == "x86_64" and shutil.which("gcc")


class Folder(unittest.TestCase):
    """A folder with Alice's sources and contracts."""
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"}))
        cls.dir = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="ode_called_")))
        cls.put("spec.ode", SPEC)
        cls.contracts = {name: cls.contract(name, source) for name, source in HERS.items()}

    @classmethod
    def put(cls, name, text):
        """Writes a file; where a source has the name of another here, it gets that one's hash."""
        (cls.dir / name).write_text(by_hash(cls.dir, text) if name.endswith(".ode") else text, encoding="utf-8")
        return cls.dir / name

    @classmethod
    def contract(cls, name, source):
        """The contract of a function in a file `NAME.acc`; gives its ID."""
        c = ode_canon.canonicalize_file(str(cls.put(name + ".ode", source)))
        cls.put(name + ".acc", c["canonical"])
        return c["contract_id"]

    @classmethod
    def pack(cls, name, source, arch="x86_64", **options):
        out = cls.dir / f"{name}.{arch}.o"
        res = ode_audit.pack_verified(str(cls.put(name + ".ode", source)), str(out), target=arch, verifier="both", **options)
        return out, res

    @classmethod
    def requires(cls, *names):
        return [(cls.dir / f"{n}.acc").read_text(encoding="utf-8") for n in names]

    def ask(self, chosen, data, *texts):
        """What each verifier says of a file with these bytes, for the contract with this ID: {verifier: (exit status, words)}."""
        with tempfile.TemporaryDirectory(dir=self.dir) as folder:
            files = [Path(folder) / str(k) for k in range(1 + len(texts))]
            for f, body in zip(files, (data, *(t.encode() for t in texts))): f.write_bytes(body)
            runs = {name: subprocess.run([exe, chosen, *files], capture_output=True, text=True) for name, exe in VERIFIERS.items()}
        return {name: (r.returncode, (r.stdout + r.stderr).strip()) for name, r in runs.items()}

    def bad_source(self, source, message, arch="x86_64", **options):
        with self.assertRaises((ValueError, SystemExit)) as caught:
            self.pack("bad", source, arch, **options)
        self.assertRegex(str(caught.exception), message)


class Calls(Folder):
    def test_the_caller_first_then_what_it_calls(self):
        given = {"bob": (BOB, ["answer"]), "next": (NEXT, ["twice"]), "same": (SAME, ["twice"]), "loop": (LOOP, ["answer"]), "helped": (HELPED, ["answer", "twice"]),
                 **{"uses_" + n: (s, [n]) for n, s in USES.items()}}
        for arch in ARCHES:
            alice = {n: self.pack("alice_" + n, s, arch)[0].read_bytes() for n, s in HERS.items()}
            other, res = self.pack("other", OTHER_ANSWER, arch)
            self.assertEqual(res["contract_b32"], self.contracts["answer"])
            for name, (source, called) in given.items():
                with self.subTest(name, arch=arch):
                    out, res = self.pack(name, source, arch)
                    self.assertEqual((res["verdict"], sorted(res["requires"])), ("conditional", sorted(self.contracts[n] for n in called)), res)
                    self.assertEqual({v["output"] for v in res["verifiers"].values()}, {" ".join(["requires", *res["requires"]])})
                    # Whoever audits it gives the contracts, and gets the same answer.
                    again = ode_audit.audit_binary(str(out), contract=res["contract_b32"], verifier="both", requires=self.requires(*called))
                    self.assertEqual((again["verdict"], again["requires"], len(File.of(out.read_bytes()).needs)), ("conditional", res["requires"], len(called)))
                    # With what it requires it is one object that requires nothing. No proof is searched for.
                    both = self.dir / f"{name}_both.{arch}.o"
                    with mock.patch.object(prove, "discover", side_effect=AssertionError("a proof was searched for")):
                        linked = ode_link.join([out.read_bytes(), *(alice[n] for n in reversed(called))], both)
                    self.assertEqual((linked["verdict"], linked["contract_b32"]), ("shown", res["contract_b32"]), linked)
                    alone = ode_audit.audit_binary(str(both), contract=res["contract_b32"], verifier="both")
                    self.assertEqual((alone["verdict"], File.of(both.read_bytes()).needs), ("shown", ()), alone)
            # Another function that keeps her contract does as well, and gives another object.
            a, b = (ode_link.join([(self.dir / f"bob.{arch}.o").read_bytes(), x], self.dir / "with.o") for x in (alice["answer"], other.read_bytes()))
            self.assertEqual((a["verdict"], b["verdict"]), ("shown", "shown"))
            self.assertNotEqual(a["binary_b32"], b["binary_b32"])

    def library(self, name, *objects):
        """The function of the first of these objects, from a library that the system's linker makes of them all."""
        so = self.dir / f"{name}.so"
        subprocess.run(["gcc", "-shared", "-nostdlib", "-Wl,-z,noexecstack", "-o", so, *objects], check=True)
        return ctypes.CDLL(str(so))[name_of(delivered.contract_of(objects[0].read_bytes()))]

    def test_blake3(self):
        """The hash of up to 1024 bytes, by a function that calls another's compression function."""
        text = (ROOT / "examples/b3stdin/alice_blake3.ode").read_text(encoding="utf-8")
        at = [*map(text.index, ("use vec", "spec fn", "inline fn", "fn b3_load_block")), len(text)]
        use, spec, hers, his = (text[a:b] for a, b in zip(at, at[1:]))
        self.put("blake3_spec.ode", spec)
        with_spec = lambda code: use + 'use b3 = "blake3_spec.ode"\n' + re.sub(r"\b(?=b3_(compress|block_byte|block64|chunk_at|one_chunk)\()", "b3.", code)
        for narrow in ("length: u32", "flags: vartime u32"): hers = hers.replace(narrow, narrow.replace("u32", f"u64 in 0..{2 ** 32}"))
        hers = with_spec(hers.replace("fn b3_compress1", 'extern "C" fn b3_compress1').replace("    stack(0)\n", "    needs(x86_64: avx)\n    stack(0)\n", 1))
        his = with_spec('extern "C" fn compress = "compress.acc"\n' + his.replace("b3_compress1(", "compress("))
        for arch in ARCHES:
            with self.subTest(arch=arch):
                alice, res = self.pack("compress", hers, arch)
                self.assertEqual(res["verdict"], "shown", res)
                self.put("compress.acc", res["canonical_acc"])
                bob, his_res = self.pack("chunk", his, arch)
                self.assertEqual((his_res["verdict"], his_res["requires"]), ("conditional", [res["contract_b32"]]), his_res)
                one = self.dir / f"blake3.{arch}.o"
                self.assertEqual(ode_link.join([bob.read_bytes(), alice.read_bytes()], one)["verdict"], "shown")
                if not RUNS or arch != "x86_64" or "avx" not in Path("/proc/cpuinfo").read_text().split(): continue
                for name, objects in (("two", [bob, alice]), ("one", [one])):
                    f = self.library("blake3_" + name, *objects)
                    f.argtypes, f.restype = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_size_t], None
                    for n in (0, 1, 63, 64, 65, 1023, 1024):
                        digest = (ctypes.c_uint32 * 8)()
                        f(digest, bytes(k % 251 for k in range(n)), n)
                        self.assertEqual(base64.b32encode(bytes(digest)).decode().lower().rstrip("="), id_of(bytes(k % 251 for k in range(n))), (name, n))

    @unittest.skipUnless(RUNS, "runs what the system's linker makes of the objects")
    def test_what_runs(self):
        alice, bob, twice, helped = (self.pack(n, s)[0] for n, s in (("alice", ANSWER), ("bob", BOB), ("twice_", TWICE), ("helped", HELPED)))
        want = {"bob": [42] * 50, "helped": [4 * x + 84 for x in range(50)]}
        for name, objects in (("bob", [bob, alice]), ("helped", [helped, alice, twice])):
            one = self.dir / f"{name}_one.o"
            self.assertEqual(ode_link.join([o.read_bytes() for o in objects], one)["verdict"], "shown")
            # The objects as they were delivered, and the one that is made of them.
            for k, files in enumerate((objects, [one])):
                f = self.library(f"{name}{k}", *files)
                f.argtypes, f.restype = [ctypes.c_uint64], ctypes.c_uint64
                self.assertEqual([f(x) for x in range(50)], want[name], (name, k))

    def test_the_object_names_the_contract_and_has_no_text_of_it(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                out, _ = self.pack("bob", BOB, arch)
                elf = delivered.parse_elf64(out.read_bytes())
                self.assertEqual([(s["name"], s["bind"], s["type"], s["value"], s["size"]) for s in elf["symbols"] if s["name"] and s["shndx"] == 0],
                                 [("accord_" + self.contracts["answer"], 1, 0, 0, 0)])
                self.assertNotIn(b"in 0..100", out.read_bytes())

    def test_ode_check(self):
        for arch in ARCHES:
            called = [self.contracts[n] for n in ("answer", "twice")]
            res = ode_tool.run_check(str(self.put("helped.ode", HELPED)), target=arch, verifier="both")
            self.assertEqual((res["verdict"], sorted(res["requires"])), ("conditional", sorted(called)), res)
            said = io.StringIO()
            with contextlib.redirect_stdout(said):
                rc = ode_tool.main(["check", str(self.dir / "helped.ode"), "--target", arch])
            self.assertEqual(rc, 0)
            self.assertRegex(said.getvalue(), r"^conditional: help, all ")
            for cid in called: self.assertIn(f"requires a function that keeps {cid}", said.getvalue())

    def test_the_command_line(self):
        accord = lambda *words: ode(*words, tool="accord_tool.py")
        def ode(*words, tool="ode_tool.py"):
            r = subprocess.run([sys.executable, HERE / tool, *words], cwd=self.dir, capture_output=True, text=True)
            return r.returncode, r.stdout + r.stderr
        self.put("bob.ode", BOB), self.put("alice.ode", ANSWER)
        both = ["--verifier", "both"]
        for target in ("x86-64", "arm64"):
            with self.subTest(target=target):
                rc, said = ode("pack", "bob.ode", "--out", "bob.o", "--target", target, *both)
                self.assertEqual(rc, 0, said)
                self.assertIn(f"REQUIRES:          {self.contracts['answer']}\n  VERDICT:           conditional", said)
                bob_cid = re.search(r"BLAKE3\(contract\):\s+([a-z2-7]{52})", said)[1]
                rc, said = accord("verify", "bob.o", "--contract", bob_cid, *both)
                self.assertEqual(rc, 1)
                self.assertIn(self.contracts["answer"], said)
                rc, said = accord("verify", "bob.o", "--contract", bob_cid, "--requires", self.contracts["answer"], "--json", *both)
                res = json.loads(said)
                self.assertEqual((rc, res["verdict"], res["requires"]), (0, "conditional", [self.contracts["answer"]]))
                self.assertEqual(ode("pack", "alice.ode", "--out", "alice.o", "--target", target, *both)[0], 0)
                rc, said = accord("link", "bob.o", "alice.o", "--out", "both.o")
                self.assertEqual(rc, 0, said)
                self.assertRegex(said, r"VERDICT: +shown")
                rc, said = accord("verify", "both.o", "--contract", res["contract_b32"], *both)
                self.assertEqual(rc, 0, said)

    def test_only_the_hash_says_which_contract(self):
        """A folder offers files, and has no say in what a source means."""
        cid, source = self.contracts["answer"], by_hash(self.dir, BOB)
        self.assertIn(f'extern "C" fn answer = "{cid}"\n', source)
        text = (self.dir / "answer.acc").read_text()
        other = ode_canon.canonicalize(text.replace("0..100", "0..60"))
        self.assertNotEqual(other["contract_id"], cid)
        with tempfile.TemporaryDirectory(dir=self.dir) as folder:
            bob = Path(folder) / "bob.ode"
            def required(source):
                bob.write_text(source)
                return ode_audit.pack_verified(str(bob), str(bob.with_suffix(".o")), target="x86_64", verifier="both")["requires"]
            # The name of the file is of no account, not even if it is the hash of another.
            for name in ("answer.acc", "anything.acc", other["contract_id"] + ".acc"):
                file = Path(folder) / name
                file.write_text(text)
                self.assertEqual(required(source), [cid])
                file.unlink()
            # Another contract where hers was. His proof would go through with it, and that is why the source has to say which.
            for name in ("answer.acc", cid + ".acc"):
                file = Path(folder) / name
                file.write_text(other["canonical"])
                with self.assertRaisesRegex(ode_unified.UnifiedErr, f"no contract has this hash in .*There are: {name} = {other['contract_id']}"): required(source)
                self.assertEqual(required(source.replace(cid, other["contract_id"])), [other["contract_id"]])
                file.unlink()

    def test_what_is_said_of_a_wrong_name(self):
        cid, module = self.contracts["answer"], id_of(SPEC)
        def said(line):
            with self.assertRaises(ode_unified.UnifiedErr) as caught: ode_unified.parse_unified(line + BOB[BOB.index("\n"):], str(self.dir / "bob.ode"))
            return str(caught.exception)
        called, used = f'`extern "C" fn answer = "{cid}"  // answer.acc`', f'`use answer = "{module}"  // spec.ode`'
        for path in ("answer.acc", "../answer.acc"):
            self.assertIn(f"a contract is named by its hash, 52 characters that `accord id FILE` prints: {called}", said(f'extern "C" fn answer = "{path}"'))
        self.assertIn(f"a module is named by its hash, 52 characters that `ode hash FILE` prints: {used}", said('use answer = "spec.ode"'))
        self.assertIn(f"that is a contract: {called}", said(f'use answer = "{cid}"'))
        self.assertIn(f"that is a module: {used}", said(f'extern "C" fn answer = "{module}"'))
        # A hash that was copied badly: the one that begins like it is named first.
        self.assertRegex(said(f'extern "C" fn answer = "{cid[:-1]}{"a" if cid[-1] != "a" else "b"}"'), f"no contract has this hash in .* There are: answer.acc = {cid}; ")
        self.assertIn("prints; this has 51. There are: answer.acc = " + cid, said(f'extern "C" fn answer = "{cid[:-1]}"'))

    def test_names(self):
        cid = self.contracts["answer"]
        self.bad_source('use answer = "spec.ode"\n' + BOB, "duplicate name `answer`")
        self.bad_source(BOB.replace("result == 42", "result == answer(x)"), "line 4: `answer` is a function that runs")
        # What is not called is not required.
        out, res = self.pack("alone", ANSWER.replace("fn answer", "fn alone").replace('extern "C"', 'extern "C" fn answer = "answer.acc"\nextern "C"', 1))
        self.assertEqual((res["verdict"], res.get("requires")), ("shown", None))
        # A name belongs to its file.
        self.put("inner.ode", BOB.replace('extern "C" fn bob', "fn bob"))
        outer = 'use m = "inner.ode"\nextern "C" fn top(x: vartime u64 in 0..50) -> vartime u64\n    ensures result == 42\n    stack(32)\n{\n    let y: vartime u64 = %s(x)\n    return y\n}\n'
        _, res = self.pack("top", outer % "m.bob")
        self.assertEqual((res["verdict"], res["requires"]), ("conditional", [cid]), res)
        self.bad_source(outer % "m.answer", "answer")
        self.bad_source(outer % "answer", "answer")
        # A template of a module takes its names from there.
        self.put("inner.ode", 'extern "C" fn answer = "answer.acc"\ninline fn ask(mut y: u64, x: u64) {\n    y := answer(x)\n}\n')
        _, res = self.pack("top", outer.replace("    let y: vartime u64 = %s(x)\n", "    var y: vartime u64 := 0\n    m.ask(y, x)\n"))
        self.assertEqual((res["verdict"], res["requires"]), ("conditional", [cid]), res)
        self.bad_source(BOB + "fn answer() -> u64 ensures result == 1 { return 1 }\n", "`answer` names two things")

    def test_a_file_that_is_no_contract_of_a_function(self):
        for text, message in ((ANSWER, "not a contract: unexpected `FnDecl`"), ("contract f(a0: u64) -> u64 {\n    ensures result == 1\n    stack(0)\n}\n", "not in canonical form"),
                              ("executable {\n    ensures stdout == stdin\n    stack(16)\n}\n", "contract of a program"), (SPEC, "not a contract: expected 1 contract, found 0")):
            self.put("no.acc", text)
            self.bad_source(BOB.replace("answer.acc", "no.acc"), message)
        (self.dir / "no.acc").unlink()

    def test_what_the_caller_needs(self):
        # What her contract needs, the caller needs; its stack has to hold hers.
        text = (self.dir / "answer.acc").read_text()
        self.put("deep.acc", ode_canon.canonicalize(text.replace("    stack(0)", "    needs(avx2)\n    stack(400)"))["canonical"])
        deep = BOB.replace("answer.acc", "deep.acc")
        self.bad_source(deep.replace("    stack(16)\n", ""), r'extern "C" fn bob.*must declare explicit `stack')
        self.bad_source(deep.replace("stack(16)", "stack(416)"), r"needs\(avx2\)")
        _, res = self.pack("deep", deep.replace("stack(16)", "needs(avx2)\n    stack(416)"))
        self.assertEqual((res["verdict"], res["obligations"]["needs"], res["obligations"]["stack"]), ("conditional", ["avx2"], "416"), res)
        self.bad_source(deep.replace("stack(16)", "needs(avx2)\n    stack(16)"), r"stack usage is 416 bytes.*exceeding declared `stack\(16\)`")
        # With a stack that grows, the caller has to say its own.
        self.put("grows.acc", ode_canon.canonicalize("contract (n: vartime u64 in 0..100) -> vartime u64 { ensures result == 42 stack(16 + 8 * n) }")["canonical"])
        grown = BOB.replace("answer.acc", "grows.acc")
        self.bad_source(grown.replace("    stack(16)\n", ""), r'must declare explicit `stack')
        self.assertEqual(self.pack("grown", grown.replace("stack(16)", "stack(500)"))[1]["verdict"], "conditional")
        self.bad_source(grown.replace("stack(16)", "stack(200)"), "no proof of bob found")
        # Private helper calling a growing-stack callee also requires explicit `stack(...)`.
        own = grown.replace('extern "C" fn bob', "fn bob").replace("stack(16)", "stack(32 + 8 * x)") + 'fn mid(x: vartime u64 in 0..50) -> vartime u64\n    ensures result == 42\n{\n    let y: vartime u64 = bob(x)\n    return y\n}\nextern "C" fn top(x: vartime u64 in 0..50) -> vartime u64\n    ensures result == 42\n    stack(600)\n{\n    let y: vartime u64 = mid(x)\n    return y\n}\n'
        self.bad_source(own, r"the stack of `bob` grows with its arguments, so write the `stack\(...\)` of `mid`")
        self.assertEqual(self.pack("own", own.replace("    ensures result == 42\n{", "    ensures result == 42\n    stack(580)\n{", 1))[1]["verdict"], "conditional")

    def test_a_function_called_twice_with_the_same_numbers(self):
        """Both calls return one number, so the program may use either result where the contract says it once. And a number that a definition is used with is the
        same however the program and the contract come to it."""
        source = """spec fn mixed(p: u64, q: u32) -> u64 { BODY }
fn mix(p: u64, q: u32) -> u64
    ensures result == mixed(p, q)
    stack(0)
{
    return CODE
}
extern "C" fn both(x: u64 in 0..4294967296, y: u64) -> u64
    ensures result == SAYS
    stack(256)
{
    let w: u32 = u32(x)
    LINES
}
"""
        twice = "let a = mix(y, w)\n    let b = mix(y, w)\n    return "
        rows = {f"first {op} the sum of the second": (twice + f"(a +% y) {op} b", f"(mixed(y, u32(x)) +% y) {op} mixed(y, u32(x))") for op in ("&", "|", "^", "*%")}
        rows |= {f"a difference {op} another word": (f"let d: u32 = w -% 255\n    let m: u32 = w {op} d\n    let r = mix(y, m)\n    return r", f"mixed(y, u32(x) {op} (u32(x) -% 255))") for op in ("|", "^", "&")}
        for what, (lines, says) in rows.items():
            for how, body, code in (("a sum", "p +% u64(q)", "p +% u64(q)"), ("the first", "p", "p"), ("a product", "(p ^ u64(q)) *% p", "(p ^ u64(q)) *% p")):
                text = source.replace("LINES", lines).replace("SAYS", says).replace("BODY", body).replace("CODE", code)
                for arch in ARCHES:
                    with self.subTest(what, how=how, arch=arch): self.assertEqual(self.pack("twice_over", text, arch)[1]["verdict"], "shown")
            with self.subTest(what, how="of another number"): self.bad_source(text.replace("mixed(y, u32(x)", "mixed(y +% 1, u32(x)", 1), "refused|no proof")

    def test_what_her_contract_does_not_allow(self):
        self.bad_source(BOB.replace("0..50", "0..200"), "no proof|refused in bob")                 # an argument out of her range
        self.bad_source(BOB.replace("result == 42", "result == 43"), "no proof|refused in bob")    # a result that she does not promise
        self.bad_source(BOB.replace("x: vartime", "x:"), "no proof|refused in bob|vartime")        # her trace may show what his may not
        # A definition with her definition's name, that says something else.
        self.put("other.ode", SPEC.replace("{ x + x }", "{ x + x + x }"))
        self.bad_source(NEXT.replace("spec.ode", "other.ode"), "no proof|refused in next")


class Objects(Folder):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.of = {(n, a): cls.pack(n, s, a)[0].read_bytes() for a in ARCHES
                  for n, s in (("bob", BOB), ("alice", ANSWER), ("other", OTHER_ANSWER), ("twice_", TWICE), ("next", NEXT), ("helped", HELPED))}

    def audit(self, raw, requires, verifier="both", cid=None):
        path = self.dir / "asked.o"
        path.write_bytes(raw)
        if cid is None:
            cid = ode_canon.blake3_b32(delivered.contract_of(raw))
        return ode_audit.audit_binary(str(path), contract=cid, verifier=verifier, requires=requires)

    def refused(self, raw, requires, message):
        res = self.audit(raw, requires)
        self.assertEqual(res["verdict"], "refused", res)
        self.assertFalse(ode_audit.holds(res))
        self.assertRegex("; ".join(res["errors"]), message)

    def test_exactly_the_contracts_it_calls_for(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                bob, answer, twice = self.of["bob", arch], self.requires("answer"), self.requires("twice")
                self.assertTrue(ode_audit.holds(self.audit(bob, answer)))
                self.refused(bob, [], "not in it, and has to keep the contract " + self.contracts["answer"])
                self.refused(bob, twice, "not in it, and has to keep")
                self.refused(bob, answer + twice, "calls no function that has to keep the contract " + self.contracts["twice"])
                self.refused(self.of["alice", arch], answer, "calls no function that has to keep")

    def test_the_object(self):
        for arch in ARCHES:
            bob, answer = self.of["bob", arch], self.requires("answer")
            elf = delivered.parse_elf64(bob)
            at = {n: elf["by_name"][n][0]["offset"] for n in (".symtab", ".rela.text")}
            her, = [k for k, s in enumerate(elf["symbols"]) if s["shndx"] == 0 and s["name"]]
            symbol = at[".symtab"] + 24 * her
            def changed(where, value): return bob[:where] + value + bob[where + len(value):]
            for what, raw in {
                "weak": changed(symbol + 4, b"\x20"), "a function": changed(symbol + 4, b"\x12"), "defined": changed(symbol + 6, b"\1"), "a value": changed(symbol + 8, b"\1"),
                "a size": changed(symbol + 16, b"\1"), "another kind": changed(at[".rela.text"] + 8, b"\1"), "his own symbol": changed(at[".rela.text"] + 12, struct.pack("<I", her - 1)),
                "an addend": changed(at[".rela.text"] + 16, struct.pack("<q", 4)),
            }.items():
                with self.subTest(what, arch=arch):
                    bob_cid = id_of(delivered.contract_of(bob))
                    self.assertEqual(self.audit(raw, answer, cid=bob_cid)["verdict"], "refused")
                    self.assertEqual({rc for rc, _ in self.ask(bob_cid, raw, *answer).values()}, {1})
            name = bob.index(b"accord_" + self.contracts["answer"].encode())
            self.refused(changed(name, b"printf\0"), answer, "has to keep the contract printf")
            self.refused(changed(name + 7, self.contracts["twice"].encode()), answer, "has to keep the contract " + self.contracts["twice"])

    def test_link(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                out = self.dir / f"link.{arch}.o"
                bob, alice, other, twice, helped = (self.of[n, arch] for n in ("bob", "alice", "other", "twice_", "helped"))
                for objects, message in (([bob], "no file keeps the contract " + self.contracts["answer"]), ([bob, twice], "no file keeps"), ([bob, alice, twice], "nothing requires the contract " + self.contracts["twice"]),
                                         ([bob, alice, other], "two files keep the contract"), ([helped, alice], "no file keeps the contract " + self.contracts["twice"])):
                    with self.assertRaisesRegex(ValueError, message): ode_link.join(objects, out)
                    self.assertFalse(out.exists())
                # By itself a function stays the same file. The order of the others makes no difference.
                self.assertEqual(ode_link.join([alice], out)["verdict"], "shown")
                self.assertEqual(out.read_bytes(), alice)
                self.assertEqual(ode_link.join([helped, alice, twice], out)["verdict"], "shown")
                one = out.read_bytes()
                self.assertEqual(ode_link.join([helped, twice, alice], out)["verdict"], "shown")
                self.assertEqual(out.read_bytes(), one)
                # What is linked can be linked again.
                self.put("bob.acc", delivered.contract_of(bob).decode())
                top, res = self.pack("top", BOB.replace("answer.acc", "bob.acc").replace("fn bob", "fn top").replace("0..50", "0..9").replace("stack(16)", "stack(48)"), arch)
                self.assertEqual(res["verdict"], "conditional", res)
                chain = ode_link.join([top.read_bytes(), alice, bob], out)
                self.assertEqual((chain["verdict"], chain["code"]["functions"]), ("shown", 3), chain)
                self.assertEqual(ode_link.join([bob, alice], self.dir / "inner.o")["verdict"], "shown")
                self.assertEqual(ode_link.join([top.read_bytes(), (self.dir / "inner.o").read_bytes()], out)["verdict"], "shown")
                # What two of them rely on is there once.
                third, res = self.pack("third", BOB.replace("fn bob", "fn third").replace("0..50", "0..40"), arch)
                self.put("third.acc", res["canonical_acc"])
                top, _ = self.pack("top", 'extern "C" fn bob = "bob.acc"\nextern "C" fn third = "third.acc"\nextern "C" fn top(x: vartime u64 in 0..9) -> vartime u64\n    ensures result == 84\n    stack(64)\n{\n'
                                          "    let a: vartime u64 = bob(x)\n    let b: vartime u64 = third(x)\n    return a + b\n}\n", arch)
                for others in ([alice, bob, third.read_bytes()], [third.read_bytes(), bob, alice]):
                    r = ode_link.join([top.read_bytes(), *others], out)
                    self.assertEqual((r["verdict"], r["code"]["functions"]), ("shown", 4), r)
        with self.assertRaisesRegex(ValueError, "target mismatch|different machines"):
            ode_link.join([self.of["bob", "x86_64"], self.of["alice", "arm64"]], self.dir / "mixed.o")

    def test_definitions_without_parameters(self):
        """Her contract has a constant, and a definition that takes nothing, before those that the result needs. Each keeps its place in the list by which
        a caller's proof names them."""
        self.put("step_spec.ode", STEP_SPEC)
        self.contract("steps", STEPS)
        for arch in ARCHES:
            with self.subTest(arch=arch):
                steps, res = self.pack("alice_steps", STEPS, arch)
                self.assertEqual(res["verdict"], "shown", res)
                walks, res = self.pack("walks", WALKS, arch)
                self.assertEqual((res["verdict"], res["requires"]), ("conditional", [id_of((self.dir / "steps.acc").read_bytes())]), res)
                both = ode_link.join([walks.read_bytes(), steps.read_bytes()], self.dir / "walks_both.o")
                self.assertEqual((both["verdict"], both["code"]["functions"]), ("shown", 2), both)

    def test_a_circle(self):
        """Two functions that jump to each other for ever: each keeps its contract if the other does. Both are refused together,
        and so is one that relies on itself."""
        source = 'extern "C" fn other = "%s.acc"\nextern "C" fn f(x: vartime u64 in 0..%d) -> vartime u64\n    ensures result == 1\n    stack(0)\n{\n    return other(%s)\n}\n'
        for name, end in (("ping", 100), ("pong", 101)):
            self.put(name + ".acc", ode_canon.canonicalize(f"contract (x: vartime u64 in 0..{end}) -> vartime u64 {{ ensures result == 1 stack(0) }}")["canonical"])
        for arch in ARCHES:
            with self.subTest(arch=arch):
                (ping, a), (pong, b) = self.pack("ping", source % ("pong", 100, "x"), arch), self.pack("pong", source % ("ping", 101, "0"), arch)
                self.assertEqual((a["requires"], b["requires"]), ([b["contract_b32"]], [a["contract_b32"]]))
                for objects in ((ping, pong), (pong, ping)):
                    with self.assertRaisesRegex(ValueError, "rely on each other"): ode_link.join([o.read_bytes() for o in objects], self.dir / "circle.o")
                self.bad_source(source % ("ping", 100, "x"), "relies on itself", arch)


class Answers(unittest.TestCase):
    def test_what_counts_as_an_answer(self):
        """A verifier has to name exactly what is assumed, and a result holds without a condition or with one that it names."""
        for said, assumed, good in (("shown", [], True), ("shown (2 functions, rust)\n", [], True), ("requires a b\n", ["a", "b"], True), ("requires a", [], False), ("shown", ["a"], False),
                                    ("requires a", ["a", "b"], False), ("requires a b", ["a"], False), ("requires", ["a"], False), ("refused: it requires a", ["a"], False), ("", [], False)):
            with self.subTest(said, assumed=assumed): self.assertEqual(statement.accepted(said, assumed), good)
        for res, good in (({"verdict": "shown"}, True), ({"verdict": "conditional", "requires": ["a"]}, True), ({"verdict": "conditional", "requires": []}, False), ({"verdict": None, "requires": ["a"]}, False), ({"verdict": None}, False), ({"verdict": "refused", "requires": ["a"]}, False)):
            with self.subTest(res=res): self.assertEqual(ode_audit.holds(res), good)


@dataclass(frozen=True)
class Asking(File):
    """A file that also requires contracts of functions that it does not call."""
    more: tuple = ()

    @property
    def needs(self): return super().needs + self.more


class Verifiers(Folder):
    """What each verifier takes of a file that anybody may have made. A job: the parts of the file, and the text of each contract that
    it requires."""
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.jobs = {(name, arch): cls.job(cls.pack(name, source, arch)[0]) for arch in ARCHES for name, source in (("bob", BOB), ("next", NEXT), ("helped", HELPED))}

    @classmethod
    def job(cls, path):
        file = File.of(path.read_bytes())
        texts = {name_of(text): text for text in cls.requires(*cls.contracts)}
        return [file, *(texts[n] for n in file.needs)]

    def verdicts(self, job):
        file, *texts = job
        return self.ask(id_of(file.contract), file.bytes(), *texts)

    def refuse(self, job):
        for name, (rc, said) in self.verdicts(job).items():
            self.assertEqual(rc, 1, (name, said))
            self.assertNotRegex(said, "^(shown|requires)")

    @staticmethod
    def proof(file, old, new):
        assert file.proof.count(old.encode()) == 1, old
        return replace(file, proof=file.proof.replace(old.encode(), new.encode()))

    @staticmethod
    def beside(job, text, ours, defs):
        """The job with one more function that is required to keep the contract in this text, and is not called. OURS: the names
        that its definitions have here. DEFS: the lines that define those."""
        file, *texts = job
        name, (head, rest) = name_of(text), file.proof.decode().split("for ", 1)
        last = head.rindex("fn ")
        proof = head[:last] + " ".join(["assume", name, *ours]) + "\n" + head[last:] + "".join(d + "\n" for d in defs) + "for " + rest
        return [Asking(file.target, file.functions, file.contract, proof.encode(), (name,)), *texts, text]

    def test_they_answer_alike(self):
        for (name, arch), job in self.jobs.items():
            with self.subTest(name, arch=arch):
                self.assertEqual(set(self.verdicts(job).values()), {(0, " ".join(["requires", *map(id_of, job[1:])]))})
                # The texts may stand in any order: each belongs to the function that has its hash for a name.
                self.assertEqual(self.verdicts([job[0], *job[:0:-1]]), self.verdicts(job))

    def test_in_a_statement_a_function_has_any_name(self):
        """The answer has the hash of the contract that it is assumed to keep."""
        text = self.requires("answer")[0]
        for machine, jump in (("x86-64", "i 0 5 .jmp other"), ("arm64", "i 0 4 .b other")):
            paths = [self.put("statement", f"assume other\nfn f\nmachine {machine}\n{jump}\narg a0 number\nask (bin < (name a0) (num 100))\nreturns (num 42)\nstack 0\n"),
                     self.put("proof", "for f\n"), self.put("text", text)]
            for name, exe in VERIFIERS.items():
                with self.subTest(name, machine=machine):
                    r = subprocess.run([exe, "--statement", *paths], capture_output=True, text=True)
                    self.assertEqual((r.returncode, r.stdout), (0, f"requires {id_of(text.encode())}\n"))

    def test_a_function_that_is_there(self):
        """It cannot be assumed to keep a contract as well, even the one it is shown to keep; another function can."""
        for arch in ARCHES:
            both = self.dir / "both.o"
            ode_link.join([self.pack(n, s, arch)[0].read_bytes() for n, s in (("bob", BOB), ("alice", ANSWER))], both)
            job = self.job(both)
            for text, good in ((self.requires("answer")[0], True), (job[0].contract.decode(), False)):
                with self.subTest(good=good, arch=arch):
                    said = self.verdicts(self.beside(job, text, [], []))
                    self.assertEqual({rc for rc, _ in said.values()}, {0 if good else 1}, said)

    def test_the_assume_lines(self):
        for arch in ARCHES:
            job = self.jobs["next", arch]
            file, text = job
            line = next(l for l in file.proof.decode().splitlines() if l.startswith("assume ")) + "\n"
            name, end = line.split()[1], "for " + file.functions[-1].name + "\n"
            def with_(new, *more): return [self.proof(file, line, new), text, *more]
            there = Asking(file.target, (Function(name, bytes.fromhex("c0035fd6" if arch == "arm64" else "c3")), *file.functions), file.contract,
                           (f"fn {name}\nstack 0\n" + file.proof.decode()).replace(end, f"for {name}\n" + end).encode(), (name,))
            for what, bad in {
                "no line for a text": with_(""), "no text for a line": [file], "one text more": [*job, self.requires("answer")[0]], "a text twice": [*job, text], "two lines": with_(line + line, text),
                "another function": with_("assume accord_x f0\n"), "no name for a definition": with_(f"assume {name}\n"), "one name more": with_(f"assume {name} f0 f0\n"),
                "a name that is not there": with_(f"assume {name} nothing\n"), "a name of the language": with_(f"assume {name} word\n"), "no name": with_("assume\n"),
                "after the function asked about": [replace(self.proof(file, line, ""), proof=self.proof(file, line, "").proof.replace(end.encode(), (line + end).encode())), text],
                "in the proof": [self.proof(file, end, end + line), text], "a proof of it": [self.proof(file, end, f"for {name}\n" + end), text],
                "assumed and there": [there, text],
            }.items():
                with self.subTest(what, arch=arch): self.refuse(bad)

    def test_the_text(self):
        for arch in ARCHES:
            file, text = self.jobs["next", arch]
            def of(new):                                    # the function that is called has the name of this text
                names = {name_of(text): name_of(new)}
                return [replace(self.proof(file, *next(iter(names.items()))), functions=tuple(f.renamed(names) for f in file.functions)), new]
            def with_(old, new):
                self.assertIn(old, text)
                return of(text.replace(old, new, 1))
            for what, bad in {
                "another definition": with_("a0 + a0", "a0 + a0 + 1"), "one more argument": with_("(a0: u64) -> nat\n", "(a0: u64, a1: u64) -> nat\n"),
                "a smaller range": with_("vartime u64 in 0..1000)", "vartime u64 in 0..100)"), "another result": with_("result == f0(a0)", "result == f0(a0) + 1"),
                "more stack": with_("stack(0)", "stack(4096)"), "a feature that nobody has": with_("    stack(0)", "    needs(nothing)\n    stack(0)"),
                "a feature that he does not ask for": with_("    stack(0)", f"    needs({'avx512' if arch == 'x86_64' else 'sha3'})\n    stack(0)"), "no text": of(""),
                "a definition that it has not": with_("result == f0(a0)", "result == f1(a0)"), "text after it": of(text + "x"),
                "her text under another's name": [of(text + " ")[0], text],
            }.items():
                with self.subTest(what, arch=arch): self.refuse(bad)
            # What it calls the things it binds is of no account, even if that is what a definition is called. Her result may
            # show where all that it can depend on does.
            for new in (re.sub(r"\ba0\b", "whatever", text), re.sub(r"\b[af]0\b", "f1", text), text.replace("-> vartime u64 in", "-> u64 in", 1)):
                self.assertNotEqual(new, text)
                self.assertEqual({rc for rc, _ in self.verdicts(of(new)).values()}, {0})

    def plain(self, text, defs, ours=None):
        """What both say of Bob's file if it also requires this contract. `defs`: the lines that define its definitions there. `ours`:
        their names there, if they are other ones."""
        ours = re.findall(r"spec fn (\w+)", text) if ours is None else ours.split()
        return self.verdicts(self.beside(self.jobs["bob", "x86_64"], text, ours, defs))

    def test_what_the_proof_defines(self):
        """These lines are the maker's: one that a verifier could read in another way than it is compared is refused."""
        contract = "contract (x: u64) -> u64 {\n    ensures result == %s\n    stack(%s)\n}\n"
        two = "spec fn f0(a0: u64, a1: u64) -> u64 { %s }\n" + contract % ("f0(x, 1)", 0)
        chain = "spec fn f1(a0: u64) -> u64 { a0 }\nspec fn f0(a0: u64) -> u64 { %s }\n" + contract % ("f0(x)", 0)
        fine = {
            "as it is": (two % "a0", ["def f0 a0 a1 = (name a0)"]), "under another name": (two % "a0", ["def g y x = (name y)"], "g"),
            "words": ("spec fn f0(a0: [4]u8) -> [1]u32 { words(a0) }\n" + contract % ("x", 0), ["def f0 b = (name b)"]),
            "no definition": (contract % ("x", "16"), []), "two of one name": (chain % "a0", ["def g x = (name x)"], "g g"),
            "two in their order": (chain % "f1(a0)", ["def g x = (name x)", "def h x = (call g (name x))"], "g h"),
        }
        bad = {
            "the other parameter": (two % "a1", ["def f0 a0 a1 = (name a0)"]), "one parameter less": (two % "a0", ["def f0 a0 = (name a0)"]),
            "one parameter more": (two % "a0", ["def f0 a0 a1 a2 = (name a0)"]), "two parameters of one name": (two % "a0", ["def f0 a0 a0 = (name a0)"]),
            "two parameters of one name, the last": (two % "a1", ["def f0 a0 a0 = (name a0)"]), "no line": (two % "a0", []), "no line of that name": (two % "a0", ["def f0 a0 a1 = (name a0)"], "g"),
            "the name of one of the language's": (two % "a0", ["def le_bytes a0 a1 = (name a0)"], "le_bytes"), "another name for one of the language's": (
                "spec fn f0(a0: u32) -> [1]u32 { [a0] }\n" + contract % ("x", 0), ["def f0 b = (call g (num 4) (list (name b)))", "def g n x = (list (num 0))"]),
            "one name more": (two % "a0", ["def f0 a0 a1 = (name a0)", "def g x = (name x)"], "f0 g"), "one name less": (two % "a0", ["def f0 a0 a1 = (name a0)"], ""),
            "two in the other order": (chain % "f1(a0)", ["def g x = (name x)", "def h x = (call g (name x))"], "h g"), "one of two that differ": (chain % "f1(a0)", ["def g x = (name x)"], "g g"), "a word where an expression is": ("spec fn f0(a0: u64) -> u64 { a0 + 1 }\n" + contract % ("x", 0), ["def f0 a0 = (bin + a0 (num 1))"]),
            "nothing where an expression is": ("spec fn f0(a0: u64) -> u64 { a0 + 1 }\n" + contract % ("x", 0), ["def f0 a0 = (bin + () (num 1))"]),
            "a list for an element of one": ("spec fn f0(a0: [4]u8, a1: u64) -> u8 { a0[a1] }\n" + contract % ("x", 0), ["def f0 a0 a1 = (list (name a0) (name a1))"]),
            "a longer list": ("spec fn f0(a0: u8) -> [2]u8 { [a0, 1] }\n" + contract % ("x", 0), ["def f0 a0 = (list (name a0) (num 1) (num 2))"]),
            "a shorter list": ("spec fn f0(a0: u8) -> [2]u8 { [a0, 1] }\n" + contract % ("x", 0), ["def f0 a0 = (list (name a0))"]),
            "a name that a later one hides here": ("spec fn f0(a0: u64) -> u64 { let v0 = a0 + 1 let v1 = a0 + 2 v0 }\n" + contract % ("x", 0), ["def f0 a0 = (let v (bin + (name a0) (num 1)) (let v (bin + (name a0) (num 2)) (name v)))"]),
            "a name that a later one hides there": ("spec fn f0(a0: u64) -> u64 { let v0 = a0 + 1 let v0 = a0 + 2 v0 }\n" + contract % ("x", 0), ["def f0 a0 = (let v (bin + (name a0) (num 1)) (let w (bin + (name a0) (num 2)) (name v)))"]),
            "a sum where a name is bound": ("spec fn f0(a0: u64) -> u64 { let v0 = a0 + 1 7 }\n" + contract % ("x", 0), ["def f0 a0 = (bin + (bin + (name a0) (num 1)) (num 7))"]),
            "a name that is bound nowhere": ("spec fn f0(a0: u64) -> u64 { a0 }\n" + contract % ("x", 0), ["def f0 a0 = (name v)"]),
            "a stack that shows what may not": (contract % ("x", "16 + 8 * x"), []), "a part that ends where a definition says": ("spec fn f0(a0: u64) -> u64 { a0 }\ncontract (out a: [4]u32, x: u64) {\n    ensures a[0..f0(x)] == [1, 1], a[2..4] == [1, 1]\n    stack(0)\n}\n", ["def f0 a0 = (name a0)"]),
            "a part of an array that it has not": ("spec fn f0(a0: [4]u8) -> u8 { a0.first }\n" + contract % ("x", 0), ["def f0 a0 = (field (name a0) first)"]),
        }
        for good, cases in ((True, fine), (False, bad)):
            for what, case in cases.items():
                with self.subTest(what):
                    for name, (rc, said) in self.plain(*case).items(): self.assertEqual((rc == 0, said.split()[-1] == id_of(case[0])), (good, good), (name, said))
        with self.subTest("no text for a function that is not called"):
            self.refuse(self.beside(self.jobs["bob", "x86_64"], contract % ("x", 0), [], [])[:-1])

    def test_changed_definitions(self):
        """Each verifier takes a text if and only if its definitions say what those of the proof say, whatever names they
        give to what they bind. Random definitions, in each of which one word is changed, or a name everywhere."""
        kinds = [r"\b(a\d|t|i)\b", r"\bu(8|16|32|64)\b", r"\b\w+(?=\()", r"\b\d+\b", r"(?<=\s)([-+*/%&|^]|[-+*]%|<<|>>>?)(?=\s)", r"(?<=\s)([<>]|[<>=!]=)(?=\s)"]
        def changes(r, text):
            for kind in kinds:
                words = list(re.finditer(kind, text[:text.index("contract (")]))
                for m in words:
                    others = {w[0] for w in words} - {m[0]}
                    if kind == kinds[3]: others = {str(int(m[0]) + 1), str(int(m[0]) // 2)} - {m[0]}
                    if others: yield text[:m.start()] + r.choice(sorted(others)) + text[m.end():]
            for part in re.finditer(r"(?s)spec fn (?P<head>.*?)\n}\n", text):
                own = sorted(set(re.findall(r"\b(a\d|t|i)\b", part[0])))
                for x in own:
                    for y in (*own, "z"):
                        if x != y: yield text[:part.start()] + re.sub(rf"\b{x}\b", y, part[0]) + text[part.end():]
        def said(text):
            _, defs = statement.assumed_lines("accord_more", text, {}, False)
            return {name: statement.definition_shape(line) for name, line in defs.items()}
        asked, r = [], random.Random(1)
        for seed in range(400):
            w = test_meaning.Writer(seed, 2)
            text = w.definitions(False)
            if not w.defs or len(text) > 1500: continue
            text += "contract (x: u64) -> u64 {\n    ensures result == x\n    stack(0)\n}\n"
            here = {f"f{k}": f"more_f{k}" for k in range(len(w.defs))}
            _, defs = statement.assumed_lines("accord_more", text, here, False)
            asked.append((text, said(text), lambda new, job=self.jobs["bob", ARCHES[len(asked) % 2]], defs=defs: self.beside(job, new, defs, defs.values())))
            if len(asked) == 40: break
        count = {True: 0, False: 0, None: 0}
        def one(job):
            (text, shapes, of), new = job
            try: same = said(new) == shapes
            except test_meaning.NO_VALUE + (SystemExit,): same = None          # not Ode
            return text, new, same, self.verdicts(of(new))
        jobs = [(a, new) for a in asked for new in [a[0], *changes(r, a[0])]]
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for text, new, same, runs in pool.map(one, jobs):
                taken = {n: rc == 0 for n, (rc, _) in runs.items()}
                if len({*taken.values(), taken["lean"] if same is None else same}) > 1:
                    self.fail(f"{taken}: {[words[:200] for _, words in runs.values()]}\n--- here:\n{text}\n--- there, {same}:\n{new}")
                count[same] += 1
        self.assertGreater(min(count[True], count[False]), 300, count)

    def test_link_keeps_same_part_duplicate_defs_distinct(self):
        """Linking must not merge two distinct definitions from the same part that happen to have
        the same body (e.g. a hoisted loop-invariant comprehension matching a named `spec fn`):
        merging them can trigger a verifier name-equality shortcut and leave proof lines unread."""
        callee_src = (
            'spec fn id8(a: [8]u8) -> [8]u8 { [a[i] for i in 0..8] }\n'
            'extern "C" fn copy8(out o: [8]u8, a: [8]u8)\n'
            '    ensures o == id8(a)\n'
            '    stack(0)\n'
            '{\n'
            '    for i in 0..8 invariant o[0..i] == id8(a)[0..i] { o[i] := a[i] }\n'
            '}\n'
        )
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            cfile = d / "callee.ode"
            cfile.write_text(callee_src)
            can = ode_canon.canonicalize_file(str(cfile), contract_name="copy8")
            cid = id_of(can["canonical"].encode())
            (d / f"{cid}.acc").write_text(can["canonical"])
            caller_src = (
                f'extern "C" fn copy8 = "{cid}"\n'
                'spec fn block8(msg: []u8, pos: nat) -> [8]u8 { [msg[pos + i] for i in 0..8] }\n'
                'fn fill8(out blk: [8]u8, msg: []u8, pos: vartime u64)\n'
                '    requires pos + 8 <= msg.len\n'
                '    ensures blk == block8(msg, pos)\n'
                '{\n'
                '    for j in 0..8 invariant blk[0..j] == [msg[pos + i] for i in 0..8][0..j] {\n'
                '        blk[j] := msg[pos + j]\n'
                '    }\n'
                '}\n'
                'extern "C" fn wrap(out o: [8]u8, msg: []u8, pos: vartime u64)\n'
                '    requires pos + 8 <= msg.len\n'
                '    ensures o == block8(msg, pos)\n'
                '    stack(128)\n'
                '{\n'
                '    var tmp: [8]u8\n'
                '    fill8(out tmp, msg, pos)\n'
                '    copy8(out o, tmp)\n'
                '}\n'
            )
            bfile = d / "caller.ode"
            bfile.write_text(caller_src)
            for arch in ARCHES:
                with self.subTest(arch=arch):
                    bob, alice, both = d / f"bob_{arch}.o", d / f"alice_{arch}.o", d / f"both_{arch}.o"
                    rb = ode_audit.pack_verified(str(bfile), str(bob), fn_name="wrap", target=arch, verifier="both", stores=[str(d)])
                    self.assertEqual(rb["requires"], [cid])
                    ra = ode_audit.pack_verified(str(cfile), str(alice), fn_name="copy8", target=arch, verifier="both")
                    self.assertEqual(ra["verdict"], "shown")
                    j = ode_link.join([bob.read_bytes(), alice.read_bytes()], str(both), verifier="both")
                    self.assertEqual(j["verdict"], "shown", j)
                    self.assertTrue(all(v["ok"] for v in j["verifiers"].values()), j)

    def test_check_matches_canonical_ge_in_assumed_contract(self):
        """`ode check` normalizes `>=` / `>` in `spec fn` bodies to match canonical `.acc` contracts."""
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            callee = (
                'spec fn clamp4(a: [4]u8) -> [4]u8 { [if i >= 2 { a[i] } else { 0 } for i in 0..4] }\n'
                'extern "C" fn do_clamp4(out o: [4]u8, a: [4]u8)\n'
                '    ensures o == clamp4(a)\n'
                '    stack(64)\n'
                '{\n'
                '    o[0] := 0\n'
                '    o[1] := 0\n'
                '    o[2] := a[2]\n'
                '    o[3] := a[3]\n'
                '}\n'
            )
            cfile = d / "callee.ode"
            cfile.write_text(callee)
            r = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "accord_tool.py"), "id",
                 str(cfile), "--fn", "do_clamp4", "--target", "x86_64", "--out-dir", str(d)],
                capture_output=True, text=True, check=True,
            )
            cid = next(l.split()[1] for l in r.stdout.splitlines() if l.startswith("BLAKE3(contract):"))
            caller = (
                f'extern "C" fn do_clamp4 = "{cid}"\n'
                'spec fn clamp4(a: [4]u8) -> [4]u8 { [if i >= 2 { a[i] } else { 0 } for i in 0..4] }\n'
                'extern "C" fn wrap(out o: [4]u8, a: [4]u8)\n'
                '    ensures o == clamp4(a)\n'
                '    stack(128)\n'
                '{\n'
                '    do_clamp4(out o, a)\n'
                '}\n'
            )
            bfile = d / "caller.ode"
            bfile.write_text(caller)
            res = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "check",
                 str(bfile), "--fn", "wrap", "--target", "x86_64", "--verifier", "both"],
                capture_output=True, text=True,
            )
            self.assertEqual(res.returncode, 0, (res.stdout, res.stderr))


if __name__ == "__main__":
    unittest.main()
