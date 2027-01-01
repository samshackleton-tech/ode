"""Two decoders written in Ode: is this word, or are the bytes at this place, an instruction, and which?

    python3 examples/decode/test_decode.py

Build both verifiers and `Receipt` first. For AArch64 and for x86-64 there is a function that looks at one instruction, and a program that looks at all the
code of an ELF file. Bob makes his part of each program from Carol's two contracts alone; Alice's function is made from her order; Carol puts them
together. All of it runs on both processors, and Lean says what the contracts mean (`Arm64DecodeExec.lean`, `X86DecodeExec.lean`). On x86-64
Linux the functions are compared with the decoders of `arm64/word.py` and `core/decode.py`, and the programs say what they think of real programs, of code
that needs a feature of the processor, and of files made to mislead them.
"""
from concurrent.futures import ProcessPoolExecutor
import ctypes
from dataclasses import replace
import importlib.util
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
ROOT = HERE.parent.parent
sys.path[:0] = [str(ROOT / d) for d in ("lang", "examples", "proof-core", "kcheck", "arm64", "core")]


# Six lines of `x86.tab` here end in four bytes that a relocation speaks for: those of a call, and five of a place in the file's data, which Ode's own table
# has no more. The decoder in Ode takes any four bytes there, and `core/decode.py` does not. So here they are by their numbers: an instance, and all of them.
THERE = rb"[\x05\x0d\x15\x1d\x25\x2d\x35\x3d]"               # a ModRM byte that names a register, and a place at a distance from here
NAMED = {
    50: ("488d0500000000", rb"[\x48\x4c]\x8d" + THERE),                                    # lea rax, [rip + 0]
    72: ("e800000000", rb"\xe8"),                                                         # call +0
    116: ("0f280500000000", rb"\x44?\x0f\x28" + THERE),                                   # movaps xmm0, [rip + 0]
    117: ("c5f8280500000000", rb"\xc5[\xf8\x78]\x28" + THERE),                            # vmovaps xmm0, [rip + 0]
    161: ("62f27d48580500000000", rb"\x62[\xf2\xe2\x72\x62]\x7d\x48\x58" + THERE),        # vpbroadcastd zmm0, [rip + 0]
    172: ("62f17548fe0500000000", rb"\x62[\xf1\xe1\x71\x61][" + re.escape(bytes(range(0x05, 0x80, 8))) + rb"][\x40\x48]\xfe" + THERE),      # vpaddd zmm0, zmm1, [rip + 0]
}


class X86Table:
    """The table of this folder: its lines by number, and `core/decode.py` over those that are not in `NAMED`."""
    def __init__(self, path):
        lines = path.read_text().splitlines(keepends=True)
        ways = [i for i, line in enumerate(lines) if line.lstrip().startswith("=")]
        self.needs = [m and m[1] for m in (re.search(r"needs=(\w+)", lines[i]) for i in ways)]
        with tempfile.TemporaryDirectory(prefix="decode_table_") as d:
            rest = Path(d) / "x86.tab"
            rest.write_text("".join(line for i, line in enumerate(lines) if i not in {ways[k] for k in NAMED}))
            with mock.patch.dict(os.environ, {"ODE_TABLE": str(rest)}):
                spec = importlib.util.spec_from_file_location("x86_decode_of_this_folder", ROOT / "core" / "decode.py")
                self.decode = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(self.decode)
        plain = [k for k in range(len(ways)) if k not in NAMED]
        assert len(plain) == len(self.decode.WAYS)
        self.ways = dict(zip(plain, self.decode.WAYS))

    def sample(self, k):
        """An instance of the line with this number."""
        return bytes.fromhex(NAMED[k][0]) if k in NAMED else _instance(self.ways[k])

    def read(self, data, at):
        """(how many bytes, the feature that it needs) of the instruction at this place; None if there is none."""
        for k, (_, form) in NAMED.items():
            if m := re.compile(form + b".{4}", re.DOTALL).match(data, at): return m.end() - at, self.needs[k]
        got = self.decode.decode_with_need(data, at, 0, None) if at < len(data) else None
        return got and (got[0], got[2])


import encode as x86_encode
import delivered
import ode_audit
import ode_canon
import ode_exec_prove
import ode_link
import receipt
import table as isa_table
import word as arm64_word
from delivered import File

MACHINES = {"x86_64": "x86-64", "arm64": "arm64"}
MOST = 1769472                                  # bytes of input
RUNS = platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64")
NEED_CODE = {None: 0, "sse41": 1, "avx": 2, "avx2": 3, "avx512": 4, "sha": 5}
RET = 0xD65F03C0                                # of AArch64


def pack(source, arch, cid, out):
    res = ode_audit.pack_verified(str(HERE / f"{source}.ode"), str(out), target=arch, verifier="both")
    assert (res["verdict"], res["contract_b32"]) == ("shown", cid), (source, arch, res)
    return out


def text_of(path):
    """The bytes of the code of a file."""
    return delivered.parse_elf64(path.read_bytes())["by_name"][".text"][0]["body"]


def elf(code, *, machine, kind=1, more_code=b"", twice=False, absent=False):
    """A small ELF file with this code: perhaps in a section that is there twice, or not at all, or with another section of code beside it."""
    names, out = b"\0.shstrtab\0.text\0.text.extra\0", bytearray(64)
    headers = [bytes(64)]
    for name, type_, flags, body in ((1, 3, 0, names), *[(11, 1, 6, code)] * (0 if absent else 2 if twice else 1), *([(17, 1, 6, more_code)] if more_code else [])):
        headers.append(struct.pack("<IIQQQQIIQQ", name, type_, flags, 0, len(out), len(body), 0, 0, 1, 0))
        out += body
    out += bytes(-len(out) % 8)
    out[:64] = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", kind, machine, 1, 0, 0, len(out), 0, 64, 0, 0, 64, len(headers), 1)
    return bytes(out) + b"".join(headers)


def _instance(way):
    b = dict(way.fixed)
    for _, names in way.fields.items():
        val = None
        for k in names:
            if k in b:
                val = b[k]
                break
        if val is None:
            k0 = names[0]
            if k0 in ("D", "S", "B", "P", "b", "s"):
                val = 1 if k0 in ("S", "s") else 0
            elif k0 in ("X", "Y", "Z"):
                val = {"X": 0, "Y": 1, "Z": 2}[k0]
            elif k0 == "M":
                val = 1
            elif k0 in ("N", "n"):
                val = 0
            elif k0 in ("I", "K"):
                val = 1 if way.imm == "cb" else 0
            else:
                val = 0
        for k in names:
            if isinstance(k, str) and k not in b:
                b[k] = val
    return x86_encode.encode(way, b, 0)


X86_TABLE = X86Table(HERE / "x86.tab")


class Tables(unittest.TestCase):
    def test_every_instruction_here_is_one_of_odes(self):
        """The tables of this folder are the instructions that the two decoders were proved for. Ode's own tables may have more, and have no
        more those that read the file's data nor the moves of 64 aligned bytes; what is here and there has to mean the same."""
        for here, ode in ((HERE / "x86.tab", ROOT / "core" / "x86.tab"), (HERE / "arm64.tab", ROOT / "arm64" / "arm64.tab")):
            known = {(r.name, r.asm, r.text, str(r.effect), tuple(r.bytes)) for r in isa_table.read(str(ode))}
            gone = {r.name for r in isa_table.read(str(here)) if (r.name, r.asm, r.text, str(r.effect), tuple(r.bytes)) not in known}
            self.assertEqual(gone, {"lea_data", "const128", "broadcast_i", "paddd512c", "load512a", "store512a"} if here.name == "x86.tab" else set())


class Decoder:
    """What is the same for both. A subclass gives: `one`, `gate`: (source, contract) of the function for one instruction and of that for a file; `program`: (contract,
    its text, functions); `source`, `means`: the Lean file and its two receipts; `table`, with `other_rows`: changes to it that are other instructions."""

    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"}))
        cls.tmp = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="decode_")))
        with ProcessPoolExecutor(4) as pool:
            made = {(what, arch): pool.submit(pack, source, arch, cid, cls.tmp / f"{what}-{arch}.o") for what, (source, cid) in (("one", cls.one), ("gate", cls.gate)) for arch in MACHINES}
            cls.objects = {key: job.result() for key, job in made.items()}
        cid, order, functions = cls.program
        symbol = ode_canon.accord_symbol(cls.gate[1])
        needs = {symbol: ode_link.orders(HERE / "orders")[symbol]}
        cls.parts, cls.programs = {}, {}
        for arch, target in MACHINES.items():
            cls.parts[arch] = part = ode_exec_prove.filter_runner(target, needs, (HERE / order).read_bytes()).bytes()
            res = ode_audit.audit(part, cid, requires=needs.values(), verifier="both")
            assert (res["verdict"], res.get("requires")) == ("conditional", [cls.gate[1]]), res
            cls.programs[arch] = out = cls.tmp / f"program-{arch}"
            res = ode_link.join([part, cls.objects["gate", arch].read_bytes()], out)
            assert (res["verdict"], res["contract_b32"], res["code"]["functions"]) == ("shown", cid, functions), res

    def test_what_does_not_go_together(self):
        with self.assertRaisesRegex(ValueError, "different machines"):
            ode_link.join([self.parts["arm64"], self.objects["gate", "x86_64"].read_bytes()], self.tmp / "bad")
        with self.assertRaisesRegex(ValueError, "no file keeps the contract " + self.gate[1]):
            ode_link.join([self.parts["x86_64"], self.objects["one", "x86_64"].read_bytes()], self.tmp / "bad")
        for arch, path in self.programs.items():                            # one byte of its code is another
            file = File.of(path.read_bytes())
            first = file.functions[0]
            other = replace(file, functions=(replace(first, code=bytes([first.code[0] ^ 1]) + first.code[1:]), *file.functions[1:]))
            self.assertEqual({v["ok"] for v in ode_audit.ask(other.bytes(), self.program[0], verifier="both").values()}, {False}, arch)

    def test_what_the_contracts_mean(self):
        for cid, means, files in ((self.one[1], self.means[0], [self.objects["one", arch] for arch in MACHINES]), (self.program[0], self.means[1], [*self.programs.values()])):
            for report in receipt.receive(HERE / self.source, cid, *files):
                self.assertEqual(report["means"], [means])
            self.assertEqual(receipt.controls(HERE / self.source, files[0].read_bytes()), self.definitions[means] + (4 if files[0].suffix else 3))

    def test_the_receipts_are_about_this_table(self):
        """Lean finds what the decoder does in the text of the table. With another text it has no theorem."""
        for old, new in self.other_rows:
            with self.subTest(old), tempfile.TemporaryDirectory() as tmp:
                for f in (*HERE.glob("*.lean"), *HERE.glob("*.acc")): shutil.copy(f, tmp)
                shutil.copytree(HERE / "orders", Path(tmp) / "orders")
                text = (HERE / self.table).read_text(encoding="utf-8")
                self.assertIn(old, text)
                (Path(tmp) / self.table).write_text(text.replace(old, new, 1), encoding="utf-8")
                said, = receipt.meaning(Path(tmp) / self.source, [self.objects["one", "x86_64"]])
                self.assertEqual(said, dict.fromkeys(self.means, "another table"))

    def says(self, data, pieces=None):
        """What the program writes about this input, which may come some bytes at a time."""
        with subprocess.Popen([self.programs["x86_64"]], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            if pieces is None:
                out, _ = proc.communicate(data)
            else:                                                           # it writes at most two bytes, so nobody waits for the other
                for k in range(0, len(data), pieces):
                    proc.stdin.write(data[k:k + pieces])
                    proc.stdin.flush()
                proc.stdin.close()
                out = proc.stdout.read()
        self.assertEqual(proc.returncode, 0)
        return out

    @unittest.skipUnless(RUNS, "runs on x86-64 Linux")
    def test_what_the_program_does_with_any_input(self):
        program, arch = self.programs["x86_64"], self.about
        for data in (b"", b"0", b"0\x7fELF" + bytes(60), b"/" + self.programs[arch].read_bytes(), b":" + self.programs[arch].read_bytes(), b"0" + bytes(MOST - 1)):
            self.assertEqual(self.says(data), b"0\n")
        r = subprocess.run([program], input=b"0" + bytes(MOST), capture_output=True)
        self.assertEqual((r.returncode, r.stdout), (1, b""))
        for path in (self.programs[arch], self.objects["one", arch], self.objects["gate", arch]):        # real code, whatever features are allowed
            for policy in self.policies:
                self.assertEqual(self.says(policy.encode() + path.read_bytes()), b"1\n", (path.name, policy))
        self.assertEqual(self.says(b"0" + self.programs[arch].read_bytes(), pieces=13), b"1\n")
        for other in set(MACHINES) - {arch}:
            for path in (self.programs[other], self.objects["one", other]):
                self.assertEqual(self.says(b"0" + path.read_bytes()), b"0\n", path.name)

    def function(self, *arguments, returns):
        """The function for one instruction, called through C."""
        library = self.tmp / "one.so"
        subprocess.run(["cc", "-shared", "-o", library, self.objects["one", "x86_64"]], check=True)
        f = getattr(ctypes.CDLL(str(library)), ode_canon.accord_symbol(self.one[1]))
        f.argtypes, f.restype = arguments, returns
        return f


class Arm64(Decoder, unittest.TestCase):
    one, gate = ("arm64_decode", "py4okzjq6zptnt6ljedkxbrwfxs7wvthnutsoluntrglzyqajdia"), ("arm64_text_gate", "jx7ucugaeruoonzgg4dkrvn6gtzivrlhobtkszhjj3ix63ylkajq")
    program = "xjc3a4vhiiqcasqa4ceysr6iqa7nizocpfu7rxaalx7izjdffuca", "carol_arm64_decode.acc", 25
    source, means = "Arm64DecodeExec.lean", ("Arm64DecodeExec.word", "Arm64DecodeExec.program")
    definitions = {"Arm64DecodeExec.word": 14, "Arm64DecodeExec.program": 25}
    table, about, policies = "arm64.tab", "arm64", "0123"
    other_rows = (("= 1 01 01010 00 0 SSSSS 000000 11111 DDDDD", "= 1 01 01010 00 1 SSSSS 000000 11111 DDDDD"), ("\nxar_2d ", "\n# xar_2d "), ("needs=sha2", "needs=sha3"))

    @unittest.skipUnless(RUNS, "runs on x86-64 Linux")
    def test_one_word(self):
        decode, out = self.function(ctypes.c_char_p, ctypes.c_uint64, returns=None), ctypes.create_string_buffer(32)
        ways = arm64_word.ways(isa_table.read(str(HERE / "arm64.tab")))
        number, needs = {w.row.name: k for k, w in enumerate(ways, 1)}, {None: 0, "sha2": 1, "sha3": 2}
        rng = random.Random(20261218)
        words = {w.value for w in ways} | {w.value ^ 1 << b for w in ways for b in range(32)} | {rng.getrandbits(32) for _ in range(20000)}
        words |= {w for w, in struct.iter_unpack("<I", text_of(self.programs["arm64"]))}
        seen = set()
        for w in words:
            decode(out, w)
            row, need = struct.unpack_from("<2I", out.raw)
            known = arm64_word.decode(ways, struct.pack("<I", w))
            self.assertEqual((row, need), (number[known[0].name], needs[ways[number[known[0].name] - 1].need]) if known else (0, 0), f"{w:#010x}")
            seen.add(row)
        self.assertEqual(seen, {0, *number.values()})

    @unittest.skipUnless(RUNS, "runs on x86-64 Linux")
    def test_words_in_a_file(self):
        def file(*words, **how): return elf(b"".join(struct.pack("<I", w) for w in words), machine=183, **how)
        sha256h, xar = 0x5E004000, 0xCE800000                               # of SHA2 and of SHA3
        for words, allowed in (((RET,), "0123"), ((sha256h, RET), "13"), ((xar, RET), "23"), ((sha256h, xar, RET), "3")):
            for policy in "0123":
                self.assertEqual(self.says(policy.encode() + file(*words)), b"1\n" if policy in allowed else b"0\n", (words, policy))
        for ahead in (0x14000001, 0x54000020, 0x54000021, 0x54000022, 0x54000023, 0x54000028, 0x54000029):         # b, b.eq, b.ne, b.hs, b.lo, b.hi, b.ls to the next word
            self.assertEqual(self.says(b"0" + file(ahead, RET)), b"1\n", hex(ahead))
        for what, data in {"another policy": b"4" + file(RET), "a library": b"0" + file(RET, kind=3), "no code": b"0" + file(RET, absent=True), "code twice": b"0" + file(RET, twice=True),
                           "more code": b"0" + file(RET, more_code=struct.pack("<I", RET)), "3 bytes": b"0" + elf(b"\xc0\x03\x5f", machine=183),
                           **{f"{w:#010x}": b"0" + file(w, RET) for w in (0, 0xFFFFFFFF, 0xB4000020, 0xAA0003FF, 0xD3411400,        # none, none, cbz, mov to register 31, a shift that is not one
                                                                             0x14000002, 0x17FFFFFF, 0x54000040, 0x54FFFFE1, 0x54000048, 0x54FFFFE9)}}.items():       # branches out of the code
            with self.subTest(what): self.assertEqual(self.says(data), b"0\n")


class X86(Decoder, unittest.TestCase):
    one, gate = ("x86_decode", "wuooy4dnwttl7ndnqmwxsnmxkodaa2o4vpdeixsaef4fjzw3ugfq"), ("x86_text_gate", "jmslxyesaqour4qkfr2eixgqpd7eqjv5wi5vpsnsupmj5kiieuoq")
    program = "pks6tmjpj37er7rrc3yqz37wsutcoj5bsdih5tx2qjnc5x4zijaq", "carol_x86_decode.acc", 43
    source, means = "X86DecodeExec.lean", ("X86DecodeExec.one", "X86DecodeExec.program")
    definitions = {"X86DecodeExec.one": 24, "X86DecodeExec.program": 44}
    table, about, policies = "x86.tab", "x86_64", "0123456789"
    other_rows = ("= REX.W 01 /r", "= REX.W 02 /r"), ("EVEX.512.66.0F3A.W0 43 /r cb", "EVEX.512.66.0F3A.W0 44 /r cb"), ("needs=avx512", "needs=avx2")

    @unittest.skipUnless(RUNS, "runs on x86-64 Linux")
    def test_one_instruction(self):
        decode = self.function(ctypes.c_char_p, ctypes.c_uint64, ctypes.c_uint64, returns=ctypes.c_uint64)

        def compare(data, at=0):
            """The decoder in Ode and the table say the same: the length and the feature, or that it is no instruction."""
            got = decode(data, len(data), at)
            known = X86_TABLE.read(data, at)
            self.assertEqual((got & 15, got >> 4 & 15) if got else None, (known[0], NEED_CODE[known[1]]) if known else None, data[at:at + 16].hex())
            return got

        for k, need in enumerate(X86_TABLE.needs):
            data = X86_TABLE.sample(k)
            got = decode(data, len(data), 0)
            self.assertEqual((got & 15, got >> 4 & 15, got >> 8 & 255), (len(data), NEED_CODE[need], k + 1), data.hex())
            self.assertEqual(decode(b"\x90" + data + b"\xcc\xcc", len(data) + 3, 1), got)
            for n in range(len(data)):
                compare(data[:n])
                compare(data[:n] + bytes([data[n] ^ 1]) + data[n + 1:])
        rng = random.Random(20261219)
        for _ in range(10000): compare(rng.randbytes(rng.randint(0, 16)))
        for path in (self.programs["x86_64"], self.objects["one", "x86_64"], self.objects["gate", "x86_64"]):
            code, at = text_of(path), 0
            while at < len(code):
                got = compare(code, at)
                self.assertGreater(got, 0, (path.name, at))
                at += got & 15
            self.assertEqual(at, len(code), path.name)

    @unittest.skipUnless(RUNS, "runs on x86-64 Linux")
    def test_instructions_in_a_file(self):
        def file(code, **how): return elf(code, machine=62, **how)
        sse41, avx, avx2, avx512, sha = map(X86_TABLE.sample, (139, 126, 151, 175, 156))
        for code, allowed in ((b"", "0123456789"), (sse41, "12346789"), (avx, "234789"), (avx2, "3489"), (avx512, "49"), (sha, "56789"), (avx2 + sha, "89"), (avx512 + sha, "9")):
            for policy in "0123456789":
                self.assertEqual(self.says(policy.encode() + file(code + b"\xc3")), b"1\n" if policy in allowed else b"0\n", (code.hex(), policy))
        self.assertEqual(self.says(b"0" + file(b"".join(map(X86_TABLE.sample, range(89, 105))) + b"\xc3")), b"1\n")           # nop in all lengths
        branches, call = b"\xeb\x00\x74\x00\xe9\x00\x00\x00\x00\xe8\x00\x00\x00\x00\xc3", b"\xe8\x34\x12\x00\x00\xc3"
        for kind in (1, 2):                                                 # in an object the linker says where a call goes
            self.assertEqual(self.says(b"0" + file(branches, kind=kind)), b"1\n")
            self.assertEqual(self.says(b"0" + file(call, kind=kind)), b"1\n" if kind == 1 else b"0\n")
        for what, data in {"a library": file(b"\xc3", kind=3), "another machine": elf(b"\xc3", machine=183), "no code": file(b"\xc3", absent=True), "code twice": file(b"\xc3", twice=True),
                           "more code": file(b"\xc3", more_code=b"\xc3"), "empty code": file(b""),
                           **{code: file(bytes.fromhex(code) + b"\xc3") for code in ("0f0b", "cc", "f4", "54",                # ud2, int3, hlt, push rsp
                                                                                       "4089c0", "c4e179efc0", "488b4000",     # longer than need be: rex, vex, a zero displacement
                                                                                       "eb01", "ebfd", "7401", "75fd", "0f8401000000", "0f82f9ffffff")},      # branches out of the code
                           "half an instruction": file(b"\x48\xb8\x01\x02"),
                           "out of the program, ahead": file(b"\xe9\x01\x00\x00\x00\xc3", kind=2), "out of the program, back": file(b"\xe9\xfa\xff\xff\xff\xc3", kind=2)}.items():
            with self.subTest(what): self.assertEqual(self.says(b"0" + data), b"0\n")


if __name__ == "__main__":
    unittest.main()
