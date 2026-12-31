#!/usr/bin/env python3
"""A program that writes the hash of its input, from parts that are made apart (`examples/b3stdin`).

Bob makes `_start` and a function that writes hexadecimal digits, and proves them from Alice's contracts before her library exists. Two
libraries of hers keep these. Each gives a program with what Bob made, and no proof is searched for then. The program with Alice's
function for one chunk takes up to 1024 bytes. The other takes any number, and calls five functions of hers."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
import json
import os
from pathlib import Path
import platform
import resource
import shutil
import socket
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck", "examples/b3stdin"):
    if str(ROOT / d) not in sys.path:
        sys.path.insert(0, str(ROOT / d))

import build_b3stdin as b3
import delivered
import ode_audit
import ode_exec_prove as ep
import ode_link
import prove
from delivered import File, Function
from ode_canon import accord_symbol, blake3_b32 as id_of, canonicalize

B3 = ROOT / "examples/b3stdin"
ARCHES = {"x86_64": "x86-64", "arm64": "arm64"}
ONE_CHUNK = {"alice_blake3": ["blake3_one_chunk"], "alice_blake3_alt": ["blake3_one_chunk_v2"]}
STREAM = {"alice_blake3_stream": [*b3.STREAM_B3_SYMS], "alice_blake3_stream_alt": [f + "_v2" for f in b3.STREAM_B3_SYMS]}
VECTORS = [(bytes(i % 251 for i in range(c["input_len"])), (c["hash"][:64] + "\n").encode())
           for c in json.loads((ROOT / "reference/blake3-servil/test_vectors/test_vectors.json").read_text())["cases"]]


def runs_with(arch):
    """The words before a program that this machine needs to run it; None if it cannot."""
    here = {"AMD64": "x86_64", "aarch64": "arm64"}.get(platform.machine(), platform.machine())
    if sys.platform != "linux" or here == arch:
        return [] if sys.platform == "linux" else None
    emulator = shutil.which("qemu-aarch64") or shutil.which("qemu-aarch64-static")
    return [emulator] if emulator and arch == "arm64" else None


@dataclass
class Kit:
    """What there is for one processor before Alice delivers."""
    arch: str
    order: bytes            # the contract of the program
    needs: dict             # those of the functions that are hers: {name: text}
    hexer: bytes            # Bob's function that writes digits
    start: File             # his `_start`, which requires that function too
    runner: bytes           # both of his in one file

    @property
    def target(self): return ARCHES[self.arch]


def pack(folder, source, function, arch):
    """The object of one function in a file of the example."""
    out = folder / f"{function}.{arch}.o"
    res = ode_audit.pack_verified(str(folder / source if (folder / source).exists() else B3 / source), str(out), fn_name=function, target=arch, stores=[str(ROOT / "std")], verifier="both")
    assert res["verdict"] == "shown", res
    return out.read_bytes()


def kit(folder, arch, form=""):
    order, needs = (B3 / f"carol_b3stdin{form}_{arch}.acc").read_bytes(), ode_link.orders(B3 / "orders" / (form.strip("_") or "1k") / arch)
    hexer = pack(folder, "bob_hex.ode", "hex64_nl", arch)
    start = b3.runner(ARCHES[arch], needs, order, bool(form), hexer)
    return Kit(arch, order, needs, hexer, start, ode_link.joined([start.bytes(), hexer], requires=needs).bytes())


def ask(file, *texts, cid=None):
    """The exit status of each verifier for the contract that a file carries."""
    return {name: v["returncode"] for name, v in ode_audit.ask(file.bytes(), cid or id_of(file.contract), requires=texts, verifier="both").items()}


SHOWN, REFUSED = ({"lean": rc, "rust": rc} for rc in (0, 1))


def proof_with(file, *changes):
    """The file with these changes in its proof, each of something that is there once."""
    proof = file.proof
    for old, new in changes:
        assert proof.count(old) == 1, (proof.count(old), old)
        proof = proof.replace(old, new)
    return replace(file, proof=proof)


class Program(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"}))
        cls.dir = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="ode_b3stdin_")))

    def the_caller_first(self, kit, libraries, vectors):
        """Bob's part is shown on the condition of her contracts. Then each library of hers makes a program with it, which is shown
        and hashes. Gives these programs, and the objects of her first library."""
        self.assertEqual(set(File.of(kit.runner).needs), set(kit.needs))
        res = ode_audit.audit(kit.runner, id_of(kit.order), requires=kit.needs.values(), verifier="both")
        self.assertEqual((res["verdict"], {accord_symbol(i) for i in res["requires"]}), ("conditional", set(kit.needs)), res)
        programs, hers = [], {}
        for source, functions in libraries.items():
            hers[source] = [pack(self.dir, source + ".ode", f, kit.arch) for f in functions]
            out = self.dir / f"{source}.{kit.arch}"
            with mock.patch.object(prove, "discover", side_effect=AssertionError("a proof was searched for")):
                res = ode_link.join([kit.runner, *hers[source]], out)
                again = ode_link.joined([kit.start.bytes(), *reversed(hers[source]), kit.hexer]).bytes()
            self.assertEqual((res["verdict"], res["contract_b32"]), ("shown", id_of(kit.order)), res)
            self.assertEqual(res["code"]["functions"], sum(len(File.of(data).functions) for data in [kit.runner, *hers[source]]))
            self.assertEqual((File.of(again).is_program, ask(File.of(again))), (True, SHOWN))      # in one step, or in two
            programs.append(File.of(out.read_bytes()))
            if (words := runs_with(kit.arch)) is not None: self.it_hashes([*words, out], vectors)
        self.assertEqual([[File.of(d).contract for d in l] for l in hers.values()], [[File.of(d).contract for d in [*hers.values()][0]]] * 2)
        self.assertNotEqual(programs[0].functions, programs[1].functions)
        return programs, [*hers.values()][0]

    def it_hashes(self, command, vectors):
        for data, digest in vectors:
            r = subprocess.run(command, input=data, capture_output=True)
            self.assertEqual((r.returncode, r.stdout, r.stderr), (0, digest, b""), len(data))
        data, digest = max((v for v in vectors if len(v[0]) <= 2049), key=lambda v: len(v[0]))
        self.assertEqual(self.outcomes(command, data), self.right(digest))

    def outcomes(self, command, data):
        """What a program does with this input: as one piece, byte by byte, with no output to write to, and with too little room for it."""
        def byte_by_byte(run):
            bob, carol = socket.socketpair(socket.AF_UNIX, socket.SOCK_SEQPACKET)       # each byte is read by itself
            with bob, carol, ThreadPoolExecutor(1) as pool:
                def feed():
                    with bob:
                        for byte in data: bob.sendall(bytes([byte]))
                fed = pool.submit(feed)
                r = run(stdin=carol, stdout=subprocess.PIPE)
                carol.close()
                fed.exception()
            return r.returncode, r.stdout
        def run(first=lambda: None, **how):
            def before():
                resource.setrlimit(resource.RLIMIT_CPU, (10, 10))                   # it may be one that goes on for ever
                first()
            # A write past the limit fails, and does not end the program: Python ignores SIGXFSZ, and here a program inherits that.
            return subprocess.run(command, stderr=subprocess.DEVNULL, restore_signals=False, preexec_fn=before, **how)
        with tempfile.TemporaryFile(dir=self.dir) as f:
            little = run(lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (10, 10)), input=data, stdout=f)
            f.seek(0)
            little = little.returncode, f.read()
        whole = run(input=data, stdout=subprocess.PIPE)
        return {"whole": (whole.returncode, whole.stdout), "byte by byte": byte_by_byte(run), "no output": run(lambda: os.close(1), input=data).returncode, "little room": little}

    @staticmethod
    def right(digest):
        return {"whole": (0, digest), "byte by byte": (0, digest), "no output": 1, "little room": (1, digest[:10])}


class OneChunk(Program):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.kits = {arch: kit(cls.dir, arch) for arch in ARCHES}

    def test_the_caller_first(self):
        for arch, k in self.kits.items():
            with self.subTest(arch=arch):
                self.the_caller_first(k, ONE_CHUNK, [v for v in VECTORS if len(v[0]) <= 1024])

    # Changes of `_start`: its lines for each processor, and what a run shows that is wrong; None where a run shows nothing.
    CHANGES = {
        "it opens a file": ([("mov rax, 1\n", "mov rax, 257\n")], [("mov x8, #64\n", "mov x8, #56\n")], "whole"),
        "it writes to standard error": ([("mov rax, 1\nmov rdi, 1\n", "mov rax, 1\nmov rdi, 2\n")], [("mov x8, #64\nmov x0, #1\n", "mov x8, #64\nmov x0, #2\n")], "whole"),
        "it reads once": ([("jmp .Lread_loop\n", "")], [("b .Lread_loop\n", "")], "byte by byte"),
        "it writes once": ([("jmp .Lwrite_loop\n", "")], [("b .Lwrite_loop\n", "")], "little room"),
        "it does not end the line": ([("cmp rbx, 65\n", "cmp rbx, 64\n"), ("mov rdx, 65\n", "mov rdx, 64\n"), ("cmp rax, 65\n", "cmp rax, 64\n")],
                                     [("cmp x19, #65\n", "cmp x19, #64\n"), ("mov x2, #65\n", "mov x2, #64\n"), ("cmp x0, #65\n", "cmp x0, #64\n")], "whole"),
        "it says that all went well after an error": ([(".Lio_err:\nmov rax, 231\nmov rdi, 1\n", ".Lio_err:\nmov rax, 231\nmov rdi, 0\n")], [(".Lio_err:\nmov x8, #94\nmov x0, #1\n", ".Lio_err:\nmov x8, #94\nmov x0, #0\n")], "no output"),
        "it says that an error occurred where none did": ([("mov rdi, 0\nsyscall\n.Lio_err:\n", "mov rdi, 1\nsyscall\n.Lio_err:\n")], [("mov x0, #0\nsvc #0\n.Lio_err:\n", "mov x0, #1\nsvc #0\n.Lio_err:\n")], "whole"),
        "it returns": ([("sub rsp, 1152\n", "ret\nsub rsp, 1152\n")], [("sub sp, sp, #1152\n", "ret\nsub sp, sp, #1152\n")], "whole"),
        "it hashes five bytes": ([("mov rdx, rbx\n", "mov rdx, 5\n")], [("mov x2, x19\nbl", "mov x2, #5\nbl")], "whole"),
        "it takes more stack than it says": ([("sub rsp, 1152\n", "sub rsp, 8192\n")], [("sub sp, sp, #1152\n", "sub sp, sp, #1152\nsub sp, sp, #4080\nsub sp, sp, #4080\n")], None),
    }

    def test_programs_that_do_something_else(self):
        """No proof is found, both verifiers refuse them with the proof of the right one and with none, and a run shows why."""
        data, digest = VECTORS[7]
        for arch, k in self.kits.items():
            hers, words = pack(self.dir, "alice_blake3.ode", "blake3_one_chunk", arch), runs_with(arch)
            asm = ep.x86_asm if arch == "x86_64" else ep.arm64_asm
            real = asm.build_elf
            for what, (*changes, wrong) in {"nothing is changed": ([], [], None), **self.CHANGES}.items():
                def build_elf(name, symbol, lines, *more, **where):
                    text = "\n".join(lines) + "\n"
                    for old, new in changes[arch == "arm64"]:
                        self.assertEqual(text.count(old), 1, old)
                        text = text.replace(old, new)
                    return real(name, symbol, text.splitlines(), *more, **where)
                with self.subTest(what, arch=arch), mock.patch.object(asm, "build_elf", build_elf):
                    same = not any(changes)
                    start = File.of(b3.build_b3stdin_start(k.target, *k.start.needs)[0])
                    with_bobs = replace(k.start, functions=start.functions)
                    without = replace(with_bobs, proof=k.start.proof[:k.start.proof.index(b"for _start\n")] + b"for _start\n")
                    files = [ode_link.joined([f.bytes(), k.hexer, hers]) for f in (with_bobs, without)]
                    self.assertEqual([ask(f) for f in files], [SHOWN if same else REFUSED, REFUSED])
                    try: found = b3.runner(k.target, k.needs, k.order, False, k.hexer)
                    except (RuntimeError, ValueError): self.assertFalse(same)
                    else: self.assertEqual(ask(found, *(({File.of(k.hexer).functions[-1].name: File.of(k.hexer).contract} | k.needs)[n] for n in found.needs)), SHOWN if same else REFUSED)
                    if words is None or wrong is None and not same: continue
                    path = self.dir / "other"
                    delivered.publish(path, files[0].bytes(), mode=0o755)
                    seen, right = self.outcomes([*words, path], data), self.right(digest)
                    if same: self.assertEqual(seen, right)
                    else: self.assertNotEqual(seen[wrong], right[wrong])

    def test_how_the_proof_of_a_program_is_read(self):
        """Its lines are read like those of a function's proof (`proof-core/test_records.py`)."""
        for arch, k in self.kits.items():
            program = ode_link.joined([k.runner, pack(self.dir, "alice_blake3.ode", "blake3_one_chunk", arch)])
            head, entry = program.proof.split(b"for _start\n")
            q = next(l for l in entry.splitlines() if l.startswith(b"qdead ") and len(l.split()) == 3)  # it adds two rows
            row, large = b"d -8192 0:1\n", str(2**160).encode()
            for new in (b"d -0X2000 0:1\n", b"d -8192 0:1 1:0\n", b"d -8192 0:1 0:1\n", b"d -8192 65536:1\n"): self.assertIn(row, entry, new)
            step = lambda *words: entry.replace(q + b"\n", q + b" | " + b" ".join(words) + b"\n", 1)
            one = [b"0", b"1", b"1", b"1", b"1"]
            good = [entry, entry.replace(b"\n", b"\r\n"), entry.rstrip(b"\n"), entry.replace(b"-1152", b"-0x480"), entry.replace(row, b"d -0x2000 0:1\n", 1),
                    step(*one), step(*(b"0" + w for w in one)), step(b"0", large, b"1", large, large)]
            bad = [entry.rstrip(b"\n") + b"\r", entry.replace(b"\n", b"\r\r\n", 1), entry.replace(b"eplace ", b"eplace +", 1),
                   *(entry.replace(row, new, 1) for new in (b"d -0X2000 0:1\n", b"d -8192 0:1 1:0\n", b"d -8192 0:1 0:1\n", b"d -8192 65536:1\n")),
                   *(step(*one[:i], sign + one[i], *one[i + 1:]) for i in range(5) for sign in (b"0x", b"+", b"-", b"0_")),
                   *(entry + more for more in (b"esplit 0 999999\n", b"efold 0 0 f false false (num 1) | 999999\n", b"q 999999\n", b"qdead 999999\n",
                                               b"r 0\n", b"edead\n", b"s 0 1 1 1 1\n", b"q\n", b"qdead\n", b"q 0 |\n"))]
            for want, bodies in ((SHOWN, good), (REFUSED, bad)):
                for k_, body in enumerate(bodies):
                    with self.subTest(arch=arch, want=want, number=k_):
                        if k_: self.assertNotEqual(body, entry)
                        self.assertEqual(ask(replace(program, proof=head + b"for _start\n" + body)), want)

    def test_a_function_that_is_there_cannot_be_assumed(self):
        """Another can, though nobody calls it."""
        plain = canonicalize("contract (x: u64) -> u64 { ensures result == x stack(0) }")["canonical"].encode()
        name = accord_symbol(id_of(plain))
        for arch, k in self.kits.items():
            program = ode_link.joined([k.runner, pack(self.dir, "alice_blake3.ode", "blake3_one_chunk", arch)])
            there = program.functions[0].name
            named = lambda f: replace(f, name=name) if f.name == there else f
            for what, functions, proof, want in (
                    ("another", program.functions, program.proof, SHOWN),
                    ("one that is there", tuple(f.renamed({there: name}) for f in program.functions), program.proof.replace(b"fn %s\n" % there.encode(), b"fn %s\n" % name.encode()).replace(b"for %s\n" % there.encode(), b"for %s\n" % name.encode()), REFUSED)):
                with self.subTest(what, arch=arch):
                    self.assertEqual({f.name for f in map(named, program.functions)} - {name}, {f.name for f in program.functions} - {there})
                    file = Asking(program.target, functions, program.contract, proof.replace(b"fn _start\n", b"assume %s\nfn _start\n" % name.encode(), 1), (name,))
                    self.assertEqual(ask(file, plain), want)

    def test_the_same_code_with_another_contract(self):
        """A function that says it takes 16 bytes more of the stack keeps another contract, which Bob has not asked for."""
        text = (B3 / "alice_blake3.ode").read_text()
        self.assertEqual(text.count("stack(4096)"), 1)
        (self.dir / "deeper.ode").write_text(text.replace("stack(4096)", "stack(4112)"))
        for arch, k in self.kits.items():
            hers, other = pack(self.dir, "alice_blake3.ode", "blake3_one_chunk", arch), pack(self.dir, "deeper.ode", "blake3_one_chunk", arch)
            self.assertEqual([f.code for f in File.of(hers).functions], [f.code for f in File.of(other).functions])
            with self.assertRaisesRegex(ValueError, "nothing requires the contract|no file keeps the contract " + id_of(File.of(hers).contract)):
                ode_link.join([k.runner, other], self.dir / "none")
            self.assertFalse((self.dir / "none").exists())


@dataclass(frozen=True)
class Asking(File):
    """A file that also requires contracts of functions that it does not call."""
    more: tuple = ()

    @property
    def needs(self): return super().needs + self.more


class AnyLength(Program):
    def test_the_caller_first(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                k = kit(self.dir, arch, "_stream")
                self.assertEqual((len(k.needs), len(VECTORS)), (5, 35))
                programs, hers = self.the_caller_first(k, STREAM, VECTORS)
                self.what_bobs_part_relies_on(k)
                self.what_does_not_make_a_program(k, hers)
                # The proof of the whole program is the makers', and is looked at again.
                program, fold = programs[0], next(l for l in programs[0].proof.splitlines() if l.startswith(b"efold ") and b" | " in l)
                left, _, row = fold.rpartition(b" ")
                self.assertEqual((ask(program), ask(proof_with(program, (fold, left + (b" 0" if row != b"0" else b" 1"))))), (SHOWN, REFUSED))

    def what_bobs_part_relies_on(self, k):
        """Each contract that is required has to be given, and is read from its own text; and no other thing can stand in for it."""
        runner = File.of(k.runner)
        texts, first = [k.needs[n] for n in runner.needs], runner.needs[0]
        self.assertEqual([ask(runner, *texts), ask(runner, *reversed(texts))], [SHOWN] * 2)
        smaller = runner.contract.replace(b"stack(32768)", b"stack(16)")
        fold = next(l for l in runner.proof.splitlines() if l.startswith(b"efold ") and b"|" in l)
        mark, pc, offset, tail = fold.split(b" ", 3)
        self.assertEqual(ask(proof_with(runner, (fold, b" ".join([mark, pc, hex(int(offset)).encode(), tail]))), *texts), SHOWN)
        # Two of its calls exchanged: it requires the same contracts.
        start = runner.functions[-1]
        a, b = ((at, name) for at, name in start.calls[:2])
        self.assertNotEqual(a[1], b[1])
        other = replace(runner, functions=(*runner.functions[:-1], Function(start.name, start.code, ((a[0], b[1]), (b[0], a[1]), *start.calls[2:]))))
        self.assertEqual(set(other.needs), set(runner.needs))
        lines = {l.split()[1].decode(): l for l in runner.proof.splitlines() if l.startswith(b"assume ")}
        other = proof_with(other, (b"\n".join(lines[n] for n in runner.needs), b"\n".join(lines[n] for n in other.needs)))
        for what, file, given in (
                ("no text", runner, []), ("one text missing", runner, texts[1:]), ("a text twice", runner, [texts[1], *texts[1:]]), ("one text more", runner, [*texts, runner.contract]),
                ("a proof of what is required", proof_with(runner, (b"for _start\n", b"for %s\nfor _start\n" % first.encode())), texts),
                ("less stack than it takes", replace(runner, contract=smaller), texts), ("two calls exchanged", other, [k.needs[n] for n in other.needs]),
                ("a sign before a number", proof_with(runner, (fold, b" ".join([mark, pc, b"+0", tail]))), texts)):
            with self.subTest(what, arch=k.arch): self.assertEqual(ask(file, *given), REFUSED)

    def what_does_not_make_a_program(self, k, hers):
        out, broken = self.dir / "none", replace(File.of(hers[0]), proof=b"").bytes()
        for what, files in (("one is missing", [k.runner, *hers[1:]]), ("one is there twice", [k.runner, *hers, hers[0]]), ("nobody calls it", [k.runner, k.hexer, *hers]), ("one has no proof", [k.runner, broken, *hers[1:]])):
            with self.subTest(what, arch=k.arch):
                with self.assertRaises((ValueError, KeyError)): self.assertNotEqual(ode_link.join(files, out)["verdict"], "refused")
                self.assertFalse(out.exists())


class CommandLine(Program):
    @staticmethod
    def install(root, producer, runner):
        """A copy of what a party needs: Carol only the audit, Alice and Bob the compiler and the prover too, and only Bob what makes a `_start`."""
        sys.path.insert(0, str(ROOT / "paper"))
        import make_facts
        paths = set(make_facts.AUDIT_FILES)
        if producer:
            for d in ("lang", "core", "arm64", "kcheck", "advice", "proof-core"):
                paths.update(str(f.relative_to(ROOT)) for f in (ROOT / d).glob("*.py") if not f.name.startswith("test"))
            paths |= {"proof-core/.lake/build/bin/odeprove", "core/x86.tab", "arm64/arm64.tab"}
            if runner:
                paths |= {"examples/b3stdin/bob_hex.ode", "examples/b3stdin/build_b3stdin.py"}
            else:
                paths.remove("lang/ode_exec_prove.py")
        for path in paths:
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / path, root / path)

    def test_three_parties(self):
        """Each has only his own files, and the contracts, in a folder that offers them under any name. Carol gets the deliveries in either order."""
        def ode(where, *words, fail=False, tool="lang/ode_tool.py"):
            r = subprocess.run([sys.executable, "-I", "-B", tool, *map(str, words)], cwd=where, capture_output=True, text=True, env=dict(os.environ, ODE_PROOF_CACHE="0"))
            self.assertEqual(r.returncode != 0, fail, r.stdout + r.stderr)
            self.assertNotIn("Traceback", r.stderr)
            return r.stdout
        accord = lambda where, *words, **how: ode(where, *words, tool="lang/accord_tool.py", **how)
        shortcut = self.dir / "shortcut"
        for arch, target in ARCHES.items():
            order = B3 / f"carol_b3stdin_stream_{arch}.acc"
            hers = {id_of(p.read_bytes()): p for p in (B3 / "orders/stream" / arch).iterdir()}
            alice, bob, carol = ((self.dir / arch / name) for name in ("alice", "bob", "carol"))
            for party in (alice, bob, carol):
                self.install(party, party != carol, party == bob)
                (party / "contracts").mkdir()
                for i, p in enumerate(hers.values()): shutil.copyfile(p, party / f"contracts/{i}.acc")
                if party != alice: shutil.copyfile(order, party / "contracts/program.acc")
            shutil.copyfile(B3 / "alice_blake3_stream_alt.ode", alice / "own.ode")
            shutil.copytree(ROOT / "std", alice / "std")
            self.assertFalse((alice / "lang/ode_exec_prove.py").exists())
            self.assertEqual([p.name for p in bob.rglob("*.ode")], ["bob_hex.ode"])
            self.assertFalse(any(carol.rglob("*.ode")) or (carol / "proof-core/prove.py").exists() or (carol / "proof-core/.lake/build/bin/odeprove").exists())

            b, both, store = id_of(order.read_bytes()), ["--verifier", "both"], ["--store", "contracts"]
            conditional = ["--contract", b, "--requires", *hers, *store]
            for party in ((bob, alice) if arch == "arm64" else (alice, bob)):
                if party == alice:
                    made = json.loads(ode(alice, "pack", "own.ode", "--contract", *hers, "--out", "library.a", "--target", target, *both, "--json"))
                    self.assertEqual((made["verdict"], len(made["members"])), ("shown", 5))
                    ode(alice, "pack", "own.ode", "--contract", *[*hers][1:], "--out", "less.a", "--target", target, *both, fail=True)
                    shutil.copyfile(alice / "library.a", carol / "library.a")
                    self.assertEqual(json.loads(accord(carol, "verify", "library.a", "--contract", *hers, "--json")), made)
                    accord(carol, "verify", "library.a", "--contract", *[*hers][1:], fail=True)
                    accord(carol, "verify", "library.a", fail=True)
                else:
                    made = json.loads(ode(bob, "build-runner", *conditional, "--out", "runner.o", "--target", target, *both, "--json", tool="examples/b3stdin/build_b3stdin.py"))
                    self.assertEqual((made["verdict"], set(made["requires"])), ("conditional", set(hers)))
                    shutil.copyfile(bob / "runner.o", carol / "runner.o")
                    self.assertEqual(json.loads(accord(carol, "verify", "runner.o", *conditional, *both, "--json"))["verifiers"], made["verifiers"])
                    self.assertRegex(said := accord(carol, "verify", "runner.o", *conditional), "VERDICT: +conditional")
                    accord(carol, "verify", "runner.o", "--contract", b, fail=True)
                    accord(carol, "verify", "runner.o", *conditional[:-2], fail=True)               # no folder has the texts
                self.assertFalse(any(party.rglob("*.proof")))
            accord(carol, "link", "runner.o", "--out", "program", fail=True)
            self.assertFalse((carol / "program").exists())
            self.assertRegex(accord(carol, "link", "runner.o", "library.a", "--out", "program"), "VERDICT: +shown")
            actual = json.loads(accord(carol, "verify", "program", "--contract", b, *both, "--json"))
            self.assertEqual((actual["verdict"], actual["target"], actual["obligations"]["stack"]), ("shown", target, "32768"))
            accord(carol, "verify", "program", *conditional, fail=True)                         # it requires nothing any more
            # The same in one step, where all of it is there.
            ode(ROOT, "build-exec", "--impl", "alt", "--target", target, *both, "--out", shortcut, tool="examples/b3stdin/build_b3stdin.py")
            self.assertEqual(shortcut.read_bytes(), (carol / "program").read_bytes())
            if (words := runs_with(arch)) is not None: self.it_hashes([*words, carol / "program"], VECTORS[::6])
        # The other runner is for another contract, which says the same in the names that all canonical texts have.
        r = subprocess.run([sys.executable, "-I", "-B", "examples/b3stdin/build_b3stdin.py", "build-runner", "--preset", "b3stdin-1k", *conditional, "--target", target, "--out", "none.o"], cwd=bob, capture_output=True, text=True)
        self.assertEqual(r.returncode, 2, r.stderr)
        self.assertRegex(r.stderr, f"^build_b3stdin: this preset makes a program for the contract [a-z2-7]{{52}}, and not for {b}$")


# A program that reads nothing, and writes what its functions make: how a contract says bytes in words of four and of eight bytes.
WORDS = {
    "four": ("""\
spec fn z16() -> [16]u8 { [0 for i in 0..16] }
spec fn w0(b: [16]u8) -> [4]u32 { [words(b)[i] for i in 0..4] }

extern "C" fn emit_z16(out dst: [16]u8)
    ensures dst == z16()
    stack(0)
{
""" + "".join(f"    dst[{i}] := 0\n" for i in range(16)) + """\
}

extern "C" fn emit16(out dst: [4]u32, b: [16]u8)
    ensures dst == w0(b)
    needs(x86_64: avx)
    stack(0)
{
    let v: u32x4 = b.u32x4(0)
    dst.u32x4(0) := v
}
""", ["emit_z16", "emit16"], """\
spec fn z16() -> [16]u8 { [0 for i in 0..16] }
spec fn w0(b: [16]u8) -> [4]u32 { [words(b)[i] for i in 0..4] }

executable {
    requires stdin.len <= 0
    ensures stdout == bytes_of(w0(z16()))
    needs(avx)
    stack(128)
}
""", bytes(16), ["lea rdi, [rsp + 16]", "call emit_z16", "lea rdi, [rsp + 0]", "lea rsi, [rsp + 16]", "call emit16"]),
    "eight": ("""\
spec fn pack64(x: u64) -> [1]u64 { [x for i in 0..1] }

extern "C" fn emit8(out dst: [1]u64)
    ensures dst == pack64(0x44434241)
    stack(0)
{
    dst[0] := 0x44434241
}
""", ["emit8"], """\
spec fn pack64(x: u64) -> [1]u64 { [x for i in 0..1] }

executable {
    requires stdin.len <= 0
    ensures stdout == le_bytes(8, pack64(0x44434241))
    stack(128)
}
""", b"ABCD\0\0\0\0", ["lea rdi, [rsp + 0]", "call emit8"]),
}


class Words(Program):
    def test_words_of_four_and_of_eight_bytes(self):
        for what, (source, functions, order, output, calls) in WORDS.items():
            with self.subTest(what):
                (self.dir / "words.ode").write_text(source)
                order, n = canonicalize(order)["canonical"].encode(), len(output)
                made = []
                for f in functions:
                    res = ode_audit.pack_verified(str(self.dir / "words.ode"), str(self.dir / "words.o"), fn_name=f, target="x86_64", verifier="both")
                    self.assertEqual(res["verdict"], "shown", res)
                    made.append((f, res["symbol"], (self.dir / "words.o").read_bytes()))
                lines, where = ["sub rsp, 64", "mov rax, 0", "mov rdi, 0", "mov rsi, rsp", "mov rdx, 1", "syscall", "cmp rax, 0", "je .eof", "jmp .err", ".eof:", *calls, "mov rbx, 0",
                                ".wloop:", f"cmp rbx, {n}", "je .wdone", "mov rax, 1", "mov rdi, 1", "lea rsi, [rsp + 0]", "add rsi, rbx", f"mov rdx, {n}", "sub rdx, rbx", "syscall", f"cmp rax, {n}",
                                "ja .err", "add rbx, rax", "jmp .wloop", ".wdone:", "mov rax, 231", "mov rdi, 0", "syscall", ".err:", "mov rax, 231", "mov rdi, 1", "syscall"], {}
                for f, symbol, _ in made: lines = [f"call {symbol}" if l == f"call {f}" else l for l in lines]
                start = ep.x86_asm.build_elf("_start", "_start", lines, [], where=where)
                contracts = {symbol: File.of(data).contract for _, symbol, data in made}
                stack, most, writes = ep.parse_exec_contract_params(order)
                left = ep.r_sub(ep.r_const(n), ep.r_var(2))
                places = {where[".wloop"]: dict(pc=where[".wloop"], nvars=3, sp_off=-64, failed=False, stdin_eof=True, keep=[ep.RSP], loop_vars=[(ep._reg_idx(False, "rbx"), 2)], facts=[left],
                                                stdin_pos=ep.r_var(1), stdout_run=(writes, n, ep.r_var(2)), spans=[("specBytes", -64, n, writes)], decreases=left)}
                proof = ep.prove_start_elf(start, "x86-64", stack, most, writes, ep.parse_callee_contracts_from_acc("x86-64", contracts, order), places, defs=ep.parse_defs_from_acc("x86-64", order, contracts))
                out = self.dir / what
                res = ode_link.join([ep.start_file("x86-64", start, order, contracts, proof).bytes(), *(data for *_, data in made)], out)
                self.assertEqual(res["verdict"], "shown", res)
                if (words := runs_with("x86_64")) is not None:
                    r = subprocess.run([*words, out], stdin=subprocess.DEVNULL, capture_output=True)
                    self.assertEqual((r.returncode, r.stdout), (0, output))


if __name__ == "__main__":
    unittest.main()
