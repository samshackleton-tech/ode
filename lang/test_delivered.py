#!/usr/bin/env python3
"""The file that is delivered. For given parts there is one, and each verifier takes no other.

A linker acts on more of a file than its code. Before December 23, 2026 nobody looked at that, and three changed objects were called
`shown`, whose contract says 42. Linked and run on x86-64,
  - one that also held LTO code for the same name returned 99: plain `cc` (GCC 15.2.0) had compiled and used that code;
  - one with a section of compact relocations (SHT_CREL) returned 87: LLD 21.1.8 had changed a constant;
  - one with a mergeable `.text` returned 0: LLD had joined equal pieces of the code.
"""
import base64
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import json
import os
from pathlib import Path
import platform
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import delivered
import ode_audit
import ode_canon
import ode_exec_prove
import ode_link
from delivered import File, Function
from elf_fixture import rebuild, with_section

VERIFIERS = {"lean": ROOT / "proof-core/.lake/build/bin/accord-verify-lean", "rust": ROOT / "proof-core/verify2-rs/target/release/accord-verify-rust"}
ARCHES = {"x86_64": "x86-64", "arm64": "arm64"}
RUNS = sys.platform == "linux" and platform.machine() == "x86_64"

# A function, with a private one that it calls twice.
F = """\
fn twice(x: vartime u64 in 0..100) -> vartime u64
    ensures result == x + x
{
    return x + x
}

extern "C" fn f(x: vartime u64 in 0..50) -> vartime u64
    ensures result == x + x + x + x + 3
    stack(64)
{
    let t: vartime u64 = twice(x)
    let u: vartime u64 = twice(t)
    return u + 3
}
"""

# What a program calls that says whether its input begins with an `a`.
TAG = """\
spec fn first_is_a(s: []u8) -> u8 { if s.len >= 1 && s[0] == 97 { 1 } else { 0 } }

extern "C" fn tag_first(out dst: [1]vartime u8, s: []vartime u8)
    requires s.len <= 1024
    ensures dst == [first_is_a(s) for i in 0..1]
    stack(64)
{
    if s.len >= 1 {
        let b: vartime u64 = s[0]
        if b == 97 {
            dst[0] := 1
            return
        }
    }
    dst[0] := 0
}
"""


class Delivered(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dir = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="ode_delivered_")))
        cls.objects = {arch: cls.pack("f", F, arch)[0] for arch in ARCHES}
        cls.tags = {arch: cls.pack("tag", TAG, arch) for arch in ARCHES}
        cls.programs = {arch: cls.program(arch) for arch in ARCHES}
        cls.files = {("object", a): d for a, d in cls.objects.items()} | {("program", a): d for a, d in cls.programs.items()}
        cls.ids = {key: ode_canon.blake3_b32(delivered.contract_of(data)) for key, data in cls.files.items()}

    @classmethod
    def pack(cls, name, source, arch):
        """The bytes of the object with this function, and the audit's report."""
        path, out = cls.dir / f"{name}.ode", cls.dir / f"{name}.{arch}.o"
        path.write_text(source)
        res = ode_audit.pack_verified(str(path), str(out), target=arch, verifier="both")
        assert res["verdict"] == "shown", res
        return out.read_bytes(), res

    @classmethod
    def program(cls, arch):
        """The bytes of a program that calls `tag_first`."""
        hers, res = cls.tags[arch]
        order = ode_canon.exec_contract_from_lib(res["canonical_acc"])["canonical"].encode()
        start = ode_exec_prove.filter_runner(ARCHES[arch], {res["symbol"]: res["canonical_acc"].encode()}, order)
        out = cls.dir / f"tag.{arch}"
        res = ode_link.join([start.bytes(), hers], out)
        assert res["verdict"] == "shown", res
        return out.read_bytes()

    def runs(self, *words):
        """What each verifier answers: {verifier: (exit status, words)}."""
        done = {name: subprocess.run([exe, *words], capture_output=True, text=True) for name, exe in VERIFIERS.items()}
        return {name: (r.returncode, r.stdout + r.stderr) for name, r in done.items()}

    def ask(self, what, data):
        """What each verifier says of a file with these bytes; WHAT: the contract that is chosen, or `--read`."""
        with tempfile.NamedTemporaryFile(dir=self.dir) as f:
            f.write(data)
            f.flush()
            return self.runs(what, f.name)

    def refused(self, cid, data, message=None):
        """Both verifiers refuse it. `message`: what the audit says of it besides."""
        for name, (rc, said) in self.ask(cid, data).items():
            self.assertEqual((rc, said[:9]), (1, "refused: "), (name, said))
        if message:
            res = ode_audit.audit(data, cid, verifier="both")
            self.assertEqual(res["verdict"], "refused")
            self.assertIn(message, "; ".join(res["errors"]))

    def test_every_byte_counts(self):
        """A file with one bit changed. Where that is neither code nor proof it is refused, unless it says that a function ends later, after
        instructions that do nothing and are there. A proof may say a thing in more than one way, and other code can keep the same contract:
        then both answer alike, they read the same instructions, and the program does what its contract says."""
        def one(job):
            key, i, bit = job
            changed = self.files[key][:i] + bytes([self.files[key][i] ^ bit]) + self.files[key][i + 1:]
            return {name: rc for name, (rc, _) in self.ask(self.ids[key], changed).items()}, self.ask("--read", changed) if i in parts[key][".text"] else None, changed

        parts = {key: {n: range(s["offset"], s["offset"] + s["size"]) for n, (s,) in delivered.parse_elf64(data)["by_name"].items()}
                 for key, data in self.files.items()}
        r, taken = random.Random(1), {key: [] for key in self.files}
        jobs = [(key, i, 1 << b) for key, data in self.files.items() for i in range(len(data)) if i % 16 == 0 or any(data[i - 8:i + 8])    # (some of a long row of zeros)
                for b in (range(8) if i in parts[key][".text"] else [r.randrange(8)])]
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for (key, i, bit), (rc, read, changed) in zip(jobs, pool.map(one, jobs)):
                where = [n for n, at in parts[key].items() if i in at]
                here = f"{key}: byte {i}, bit {bit}, in {where}"
                self.assertIn(sorted(rc.values()), ([0, 0], [1, 1]), here)
                if rc["lean"] == 0:
                    if where == [".symtab"]:
                        self.assertEqual(*([(f.name, f.code.rstrip(delivered.NOP[ARCHES[key[1]]])) for f in File.of(d).functions] for d in (changed, self.files[key])), here)
                    else: self.assertIn(where, ([".text"], [".accord.proof"]), here)
                    if read: taken[key].append((here, changed))
                if read:
                    self.assertEqual(read["lean"][0], read["rust"][0], (here, read))
                    if read["lean"][0] == 0: self.assertEqual(read["lean"], read["rust"], here)
        for (kind, arch), found in taken.items():
            self.assertLess(len(found), 150)
            if (kind, arch) != ("program", "x86_64") or not RUNS: continue
            for k, (here, program) in enumerate([("as it is", self.programs[arch]), *found]):
                path = self.dir / f"taken{k}"
                delivered.publish(path, program, mode=0o755)
                for data in (b"", b"a", b"b", b"ab", b"ba", b"a" * 1024, b"\0" * 1024):
                    ran = subprocess.run([path], input=data, capture_output=True)
                    self.assertEqual((ran.returncode, ran.stdout), (0, bytes([data[:1] == b"a"])), (here, data[:3]))

    def test_what_is_beside_the_parts(self):
        for key, data in self.files.items():
            with self.subTest(key):
                for bad in (data + b"\0", data[:-1], data[:-64], data[:64], b"", b"\x7fELF"): self.refused(self.ids[key], bad)

    def test_flags_and_types(self):
        """What a linker does with a section, its flags and its type say."""
        for arch, data in self.objects.items():
            for name, fields in ((".text", {"flags": 0x16, "entsize": 2}), (".text", {"flags": 0x7}), (".text", {"flags": 0x206}), (".text", {"type": 8}), (".rela.text", {"type": 9}),
                                 (".note.GNU-stack", {"flags": 4}), (".accord.proof", {"flags": 1}), (".accord.proof", {"sh_name": 0}), (".rela.text", {"info": 6})):
                with self.subTest(name, arch=arch, **fields):
                    elf = delivered.parse_elf64(data)
                    elf["by_name"][name][0].update(fields)
                    self.refused(self.ids["object", arch], rebuild(elf), "" if fields.get("type") == 8 else "where it has to be")

    def test_sections(self):
        for arch, data in self.objects.items():
            file = File.of(data)
            for name, kind, flags, body in ((".crel.text", 0x40000014, 0x40, bytes(8)), (".gnu.lto_.decls", 1, 0, bytes(8)), (".llvm.lto", 0x6FFF4C0C, 0, bytes(8)), (".deplibs", 0x6FFF4C04, 0x30, bytes(8)),
                                            (".init_array", 14, 3, bytes(8)), (".text.hot", 1, 6, bytes(8)), (".data", 1, 3, bytes(8)),
                                            (".accord.proof", 1, 0, file.proof), (".accord", 1, 0, file.contract)):       # a second one, though it says the same
                with self.subTest(name, arch=arch):
                    self.refused(self.ids["object", arch], with_section(data, name, body, kind, flags), "data beside its code" if flags & 2 else "where it has to be absent")

    def test_symbols(self):
        for arch, data in self.objects.items():
            at = delivered.parse_elf64(data)["by_name"][".symtab"][0]["offset"] + 2 * 24 + 4      # the kind of the exported function
            self.assertEqual(data[at:at + 2], bytes([0x12, 0]))
            for what, two in (("weak", (0x22, 0)), ("chosen when loaded (IFUNC)", (0x1A, 0)), ("hidden", (0x12, 2))):
                with self.subTest(what, arch=arch):
                    self.refused(self.ids["object", arch], data[:at] + bytes(two) + data[at + 2:])

    def test_relocations(self):
        """Each is a call, and they stand in the order of the code."""
        for arch, data in self.objects.items():
            one, two = struct.iter_unpack("<QIIq", delivered.parse_elf64(data)["by_name"][".rela.text"][0]["body"])
            place, kind, k, add = one
            for what, rows in {"in another order": [two, one], "one twice": [one, one, two], "one missing": [two], "none": [],
                               "for another machine": [(place, 283 if kind == 4 else 4, k, add), two], "of data": [(place, 1 if kind == 4 else 257, k, add), two],
                               "a word behind": [(place, kind, k, add + 4), two], "beside a call": [(place + 4, kind, k, add), two], "in no function": [one, two, (1 << 20, kind, k, add)],
                               "of itself": [(place, kind, 2, add), two], "of nothing": [(place, kind, 0, add), two], "of no symbol": [(place, kind, 9, add), two]}.items():
                with self.subTest(what, arch=arch):
                    elf = delivered.parse_elf64(data)
                    elf["by_name"][".rela.text"][0]["body"] = b"".join(struct.pack("<QIIq", *r) for r in rows)
                    self.refused(self.ids["object", arch], rebuild(elf), "" if what not in ("for another machine", "of data", "a word behind", "in no function", "of no symbol") else "that is no call")

    def test_a_conditional_jump_is_no_call(self):
        """A linker would write a distance over what follows it, or into it: nobody asks it to."""
        file = File.of(self.objects["x86_64"])
        *own, last = file.functions
        for jump, place in ((b"\x0f\x84", 2), (b"\x0f\x82", 2), (b"\xe9", 1), (b"\xe8", 1)):
            code, more = jump + bytes(4), place + 4
            changed = replace(file, functions=(*own, replace(last, code=code + last.code, calls=((place, own[0].name), *((at + more, f) for at, f in last.calls)))))
            with self.subTest(jump.hex()):
                self.refused(self.ids["object", "x86_64"], changed.bytes())
                self.assertEqual({rc for rc, _ in self.ask("--read", changed.bytes()).values()}, {0 if len(jump) == 1 else 1})

    def test_the_name_that_is_exported(self):
        """It is that of the contract in the file, for a function: a linker looks for nothing else. And no two functions have one name."""
        for (kind, arch), data in self.files.items():
            file = File.of(data)
            for name in ("f", "main", "_start", "h0", "accord_", "accord_" + "a" * 52, *(f"accord_{cid}" for cid in self.ids.values())):
                old, cid = file.functions[-1].name, self.ids[kind, arch]
                changed = replace(file, functions=tuple(f.renamed({old: name}) for f in file.functions), proof=file.proof.replace(old.encode(), name.encode()))
                with self.subTest(name, file=(kind, arch)):
                    if name == old: self.assertEqual({rc for rc, _ in self.ask(cid, changed.bytes()).values()}, {0})
                    elif name != "h0": self.refused(cid, changed.bytes())
            other = "x" * len(old)                          # another name first, so that each has its place in the file
            changed = replace(file, functions=tuple(f.renamed({"h0": other}) for f in file.functions), proof=file.proof.replace(b"h0", other.encode()))
            self.assertEqual({rc for rc, _ in self.ask(cid, changed.bytes()).values()}, {0})
            self.refused(cid, changed.bytes().replace(other.encode(), old.encode()))

    def test_what_the_chosen_contract_defines(self):
        """The proof does not define it again, even if it says the same."""
        for key, data in self.files.items() | {(("tag", arch), data) for arch, (data, _) in self.tags.items()}:
            file = File.of(data)
            lines = file.proof.decode().splitlines(keepends=True)
            at = lines.index(f"fn {file.functions[-1].name}\n") + 1
            own = delivered.contract_of(data).decode()
            self.assertEqual("spec fn f0(" in own, key[0] != "object")
            for name, body in (("f0", "(num 0)"), ("f0", "(ifx (bin >= (call len (name a0)) (num 1)) (index (name a0) (num 0)) (num 0))"), ("g", "(num 0)")):
                changed = replace(file, proof="".join([*lines[:at], f"def {name} a0 = {body}\n", *lines[at:]]).encode()).bytes()
                with self.subTest(name, file=key, body=body):
                    if f"spec fn {name}(" in own: self.refused(ode_canon.blake3_b32(own.encode()), changed)
                    else: self.assertEqual({rc for rc, _ in self.ask(ode_canon.blake3_b32(own.encode()), changed).values()}, {0})

    def test_a_vartime_result_depends_on_nothing_that_is_kept_out_of_the_trace(self):
        """A caller may branch on such a result. A contract that says so of what it keeps out of the trace contradicts itself, whatever the code does."""
        for arch in ARCHES:
            data, _ = self.pack("same", 'extern "C" fn same(k: u64) -> u64\n    ensures result == k\n    stack(0)\n{\n    return k\n}\n', arch)
            file = File.of(data)
            for old, new, ok in ((b"", b"", True), (b"-> u64", b"-> vartime u64", False), (b"-> u64 {\n    ensures result == a0", b"-> vartime u64 {\n    ensures result == a0\n    reveal a0", True),
                                 (b"(a0: u64) -> u64", b"(a0: vartime u64) -> vartime u64", True)):
                text = file.contract.replace(old, new); cid = ode_canon.blake3_b32(text); was, now = file.functions[-1].name, "accord_" + cid
                changed = replace(file.functions[-1], name=now)
                changed = replace(file, functions=(changed,), contract=text, proof=file.proof.replace(was.encode(), now.encode())).bytes()
                with self.subTest(text.decode(), arch=arch): self.assertEqual({rc for rc, _ in self.ask(cid, changed).values()}, {0 if ok else 1})

    def test_what_a_called_function_writes_may_show_where_all_that_it_is_computed_from_may(self):
        """A function writes 32 bytes that its contract computes from what it is given, and another branches on them. The file is asked about with the
        contract that it was made for, and with some that do not say that the byte asked about may show."""
        look = ("spec fn first(r: [32]u8) -> u64 { if r[0] & 1 == 1 { 7 } else { 9 } }\n"
                "fn look(r: [32]vartime u8) -> vartime u64 ensures result == first(r) {\n    if r[0] & 1 == 1 { return 7 }\n    return 9\n}\n")
        whole = ("spec fn mix(d: [32]u8) -> [32]u8 { [d[i] ^ 54 for i in 0..32] }\n"
                 "fn write(out r: [32]u8, d: [32]u8) ensures r == mix(d) {\n    for i in 0..32 invariant r[0..i] == mix(d)[0..i] { r[i] := d[i] ^ 54 }\n}\n")
        part = ("fn write(out r: [32]u8, d: [64]u8) ensures r == d[32..64] {\n"
                "    for i in 0..32 invariant r[0..i] == d[32..64][0..i] { r[i] := d[32 + i] }\n}\n")
        changed = ("fn write(mut r: [32]vartime u8, d: [32]u8) ensures r == old(r) with [3: d[3]] { r[3] := d[3] }\n"
                   "fn copy(out r: [32]u8, d: [32]u8) ensures r == d {\n    for i in 0..32 invariant r[0..i] == d[0..i] { r[i] := d[i] }\n}\n")
        def f(d, value, reveal="", first=""):
            return (f'extern "C" fn f(d: {d}) -> vartime u64\n    ensures result == first({value})\n{reveal}    stack(256)\n{{\n'
                    f"    var r: [32]u8\n{first}    write({'r' if first else 'out r'}, d)\n    let a = look(r)\n    return a\n}}\n")
        less = (b"-> vartime u64", b"-> u64")
        cases = [
            ("what may show", whole + f("[32]vartime u8", "mix(d)"), [[(b"[32]vartime u8", b"[32]u8"), less]]),
            ("what the contract reveals", whole + f("[32]u8", "mix(d)", "    reveal mix(d)\n"),
             [[(b"    reveal f0(a0)\n", b""), less], [(b"reveal f0(a0)", b"reveal f0(a0)[1]"), less], [(b"reveal f0(a0)", b"reveal a0[1]"), less]]),
            ("a part that it reveals", part + f("[64]u8", "d[32..64]", "    reveal d[32..64]\n"),
             [[(b"    reveal a0[32..64]\n", b""), less], [(b"reveal a0[32..64]", b"reveal a0[0..32]"), less], [(b"reveal a0[32..64]", b"reveal a0[33..64]"), less]]),
            ("an array with a byte put into it", changed + f("[32]vartime u8", "d with [3: d[3]]", first="    copy(out r, d)\n"), [[(b"[32]vartime u8", b"[32]u8"), less]]),
        ]
        for what, source, weaker in cases:
            for arch in ARCHES:
                file = File.of(self.pack("writes", look + source, arch)[0])
                for changes in ([], *weaker):
                    text = file.contract
                    for old, new in changes:
                        self.assertEqual(text.count(old), 1, (what, old, text))
                        text = text.replace(old, new)
                    cid = ode_canon.blake3_b32(text); was, now = file.functions[-1].name, "accord_" + cid
                    asked = replace(file, functions=(*file.functions[:-1], replace(file.functions[-1], name=now)), contract=text, proof=file.proof.replace(was.encode(), now.encode())).bytes()
                    with self.subTest(what, arch=arch, changes=changes): self.assertEqual({rc for rc, _ in self.ask(cid, asked).values()}, {1 if changes else 0})

    def test_how_much_code(self):
        """There is less than 128 MiB of it, so that no distance is too long for a call. (Here it begins with what is no instruction: a verifier that comes
        to read it says so.)"""
        for target in ("x86-64", "arm64"):
            for size, read in (((1 << 27) - 16, True), (1 << 27, False)):
                for name, (rc, said) in self.ask("--read", File(target, (Function("f", bytes(size)),)).bytes()).items():
                    with self.subTest(name, target=target, size=size):
                        self.assertEqual((rc, "an instruction that is not in the table" in said), (1, read), said)

    def test_a_function_without_code(self):
        for key, data in self.files.items():
            file = File.of(data)
            for k in range(len(file.functions)):
                changed = replace(file, functions=tuple(replace(f, code=b"", calls=()) if i == k else f for i, f in enumerate(file.functions)))
                with self.subTest(file=key, function=k): self.refused(self.ids[key], changed.bytes())

    def test_names(self):
        for arch, data in self.objects.items():
            elf = delivered.parse_elf64(data)
            (strings,), (symbols,) = elf["by_name"][".strtab"], elf["by_name"][".symtab"]
            own, export = strings["body"][1:].split(b"\0")[:2]
            strings["body"] = b"\0" + export + b"\0" + own + b"\0"
            symbols["body"] = bytes(24) + b"".join(struct.pack("<I", at) + symbols["body"][24 * k + 4:24 * k + 24] for k, at in ((1, len(export) + 2), (2, 1)))
            self.assertEqual([f.name.encode() for f in File.of(rebuild(elf)).functions], [own, export])
            self.refused(self.ids["object", arch], rebuild(elf), "the files differ from byte")

    @unittest.skipUnless(sys.platform == "linux", "asks Linux how much memory was needed")
    def test_functions_that_cover_each_other(self):
        """A verifier needs no more memory for them than their file is long, many times over."""
        elf = delivered.parse_elf64(self.objects["x86_64"])
        elf["by_name"][".text"][0]["body"] = bytes(1 << 20)
        elf["by_name"][".symtab"][0]["body"] = bytes(24) + struct.pack("<IBBHQQ", 1, 2, 0, 1, 0, 1 << 20) * 10_000
        path = self.dir / "covered"
        path.write_bytes(rebuild(elf))
        # Linux counts for a process also what it held before it became the verifier: so a small one starts it, not this one.
        ask = ("import resource, subprocess, sys; r = subprocess.run(sys.argv[1:], stdout=subprocess.PIPE, text=True); "
               "print(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, r.returncode, r.stdout[:9])")
        for name, exe in VERIFIERS.items():
            with self.subTest(name):
                used, code, said = subprocess.check_output([sys.executable, "-c", ask, exe, self.ids["object", "x86_64"], path], text=True).split(maxsplit=2)
                self.assertEqual((code, said), ("1", "refused: \n"))
                self.assertLess(int(used), 400_000)                         # KiB; their code 10,000 times would be 10 GiB

    def test_what_the_proof_section_does_not_say(self):
        """Which instructions there are, and for which machine, the file says elsewhere; and it has no data."""
        for key, data in self.files.items():
            file = File.of(data)
            for line, good in (("", True), ("piece 16 DEADBEEF", False), ("data 0", False), ("machine x86-64", False), ("machine arm64", False), ("i 0 4 ret", False)):
                for lead in ("", " ", "\t"):
                    with self.subTest(lead + line, file=key):
                        changed = replace(file, proof=(lead + line + "\n").encode() + file.proof).bytes()
                        if good and lead != "\t": self.assertEqual({rc for rc, _ in self.ask(self.ids[key], changed).values()}, {0})
                        else: self.refused(self.ids[key], changed)

    def test_a_proof_section_of_other_functions(self):
        for key, data in self.files.items():
            file = File.of(data)
            lines = file.proof.decode().splitlines(keepends=True)
            last = max(i for i, line in enumerate(lines) if line.startswith("for "))
            self.assertEqual(ode_link.Part(data).name, file.functions[-1].name)
            for what, proof in {"empty": [], "a line before the first function": ["stack 0\n", *lines], "no first function": lines[1:], "no proof of the last": lines[:last],
                                "of one more": [*lines, "for h7\n"], "relies on more": ["assume accord_x\n", *lines]}.items():
                with self.subTest(what, file=key):
                    changed = replace(file, proof="".join(proof).encode()).bytes()
                    self.refused(self.ids[key], changed)
                    with self.assertRaisesRegex(ValueError, "its proof section is not of the functions"): ode_link.Part(changed)

    def test_a_contract_that_is_spelled_otherwise(self):
        """The verifiers read it, and the tools refuse it: this contract has one text, and here is another."""
        for arch in ARCHES:
            file = File.of(self.programs[arch])
            text = file.contract.replace(b"\nexecutable {\n", b"\nexecutable  {\n")
            self.assertNotEqual(text, file.contract)
            data = replace(file, contract=text).bytes()
            self.assertEqual({rc for rc, _ in self.ask(ode_canon.blake3_b32(text), data).values()}, {0})
            answer = ode_audit.audit(data, ode_canon.blake3_b32(text))
            self.assertEqual((answer["verdict"], len(answer["errors"])), ("refused", 1), answer)
            self.assertIn("not in canonical form", answer["errors"][0])

    def test_the_contract_that_is_chosen(self):
        """It is named by its ID, whole and in one way."""
        for key, data in self.files.items():
            with self.subTest(key):
                cid = self.ids[key]
                self.assertEqual({rc for rc, _ in self.ask(cid, data).values()}, {0})
                for other in ("a" * 52, cid[:-1], cid + "a", cid.upper(), "accord_" + cid, cid + "\n", " " + cid, "", cid[:-1] + ("a" if cid[-1] != "a" else "b")):
                    self.refused(other, data, f"the contract in this file is {cid}, and not {other}".rstrip())

    def test_the_hash_is_blake3(self):
        """An ID is the hash of the text in base 32: here of the inputs that BLAKE3's test vectors hash, whatever they say."""
        file = File.of(next(iter(self.files.values())))
        for case in json.loads((ROOT / "reference/blake3-servil/test_vectors/test_vectors.json").read_text())["cases"]:
            text = bytes(k % 251 for k in range(case["input_len"]))
            cid = base64.b32encode(bytes.fromhex(case["hash"][:64])).decode().rstrip("=").lower()
            with self.subTest(case["input_len"]):
                self.assertEqual(ode_canon.blake3_b32(text), cid)
                for name, (rc, said) in self.ask("a" * 52, replace(file, contract=text).bytes()).items():
                    self.assertEqual((rc, said.strip()), (1, f"refused: the contract in this file is {cid}, and not {'a' * 52}"), name)

    def test_the_tables_are_inside(self):
        """No file says what an instruction does but the verifier's own."""
        for target, path in (("x86-64", "core/x86.tab"), ("arm64", "arm64/arm64.tab")):
            text = (ROOT / path).read_text()
            self.assertEqual(self.runs("--table", target), {name: (0, text) for name in VERIFIERS}, target)

    def test_taken_apart_and_put_together(self):
        for (kind, arch), data in self.files.items():
            with self.subTest(kind, arch=arch):
                self.assertEqual(File.of(data).bytes(), data)
                again = self.dir / "again"
                self.assertEqual(ode_link.join([data], again)["verdict"], "shown")
                self.assertEqual(again.read_bytes(), data)
                self.assertEqual(os.access(again, os.X_OK), kind == "program")

    def test_who_may_read_and_run_it(self):
        """Whoever the one who writes it lets: his `umask` says that, as for any other file."""
        for mask in (0o022, 0o077, 0o002):
            before = os.umask(mask)
            try:
                for (kind, arch), data in self.files.items():
                    path = self.dir / "written"
                    self.assertEqual(ode_audit.publish(path, File.of(data))["verdict"], "shown")
                    self.assertEqual((path.read_bytes(), path.stat().st_mode & 0o777), (data, (0o777 if kind == "program" else 0o666) & ~mask))
            finally:
                os.umask(before)

    def test_what_an_audit_says_of_each_verifier(self):
        path = self.dir / "f.x86_64.o"
        cid = self.ids["object", "x86_64"]
        said = lambda **options: ode_audit.audit_binary(str(path), contract=cid, **options)["errors"]
        self.assertEqual(said(), [])
        self.assertRegex(said(verify_bin="/nowhere/accord-verify-lean")[0], "^Lean verifier binary not found at `/nowhere/accord-verify-lean`")
        self.assertRegex(ode_audit.audit_binary(str(self.dir / "nothing.o"), contract=cid)["errors"][0], "No such file.*nothing.o")
        self.assertRegex(ode_audit.audit_binary(str(path), contract=None)["errors"][0], "--contract must be a full 52-character")
        report = ode_audit.format_audit_report({"verdict": "refused", "verifiers": {"lean": {"ok": True, "output": "requires " + "a" * 52}, "rust": {"ok": False, "output": "refused: a call"}}})
        self.assertRegex(report, r"VERIFIERS: +lean \(requires\), rust \(refused\)\n")

    @unittest.skipUnless(sys.platform == "linux", "runs the system's linkers")
    def test_what_a_linker_makes_of_it(self):
        """The code that it writes is `File.placed`, and it keeps the contract and the proof. What it writes is no delivery."""
        linkers = {"x86_64": shutil.which("ld"), "arm64": shutil.which("ld.lld") or shutil.which("aarch64-linux-gnu-ld")}
        for arch, linker in linkers.items():
            if not linker: continue
            with self.subTest(arch=arch):
                data, image = self.objects[arch], self.dir / f"image.{arch}"
                file = File.of(data)
                subprocess.run([linker, "--gc-sections", "-e", file.functions[-1].name, "-o", image, self.dir / f"f.{arch}.o"], check=True)
                elf, (code, start) = delivered.parse_elf64(image.read_bytes()), file.placed()
                text, contract, proof = (elf["by_name"][n][0] for n in (".text", ".accord", ".accord.proof"))
                self.assertEqual((text["body"], elf["entry"] - text["addr"], contract["body"], proof["body"]), (code, start, file.contract, file.proof))
                self.refused(self.ids["object", arch], image.read_bytes())


if __name__ == "__main__":
    unittest.main()
