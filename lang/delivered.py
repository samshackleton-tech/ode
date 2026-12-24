"""The file that is delivered: a function or a program, with its contract and its proof.

For given parts there is one file, which `File.bytes` writes. Each verifier has such a writer of its own and takes no other file
(`proof-core/Object.lean`, `proof-core/verify2-rs/src/delivered.rs`), so nothing here is relied on.

A file that exports `_start` and requires nothing is a program that the system can start. There the calls are in place. In any
other file they are for a linker to fill, and relocations say where they are.
"""

from dataclasses import dataclass, replace
import itertools
import os
import struct
import tempfile

EM_X86_64 = 62
EM_AARCH64 = 183
SHT_PROGBITS = 1
SHT_SYMTAB = 2
SHT_STRTAB = 3
SHT_RELA = 4
SHT_REL = 9
SHF_ALLOC = 0x2
SHF_EXECINSTR = 0x4
STB_LOCAL = 0
STB_GLOBAL = 1
STT_FUNC = 2
R_X86_64_PC32 = 2
R_X86_64_PLT32 = 4
R_AARCH64_JUMP26 = 282
R_AARCH64_CALL26 = 283

CONTRACT_SECTION = ".accord"
PROOF_SECTION = ".accord.proof"

CODE = 0x401000                 # where a program's code is loaded; the page before it has the head of the file
PAGE = 0x1000
NOP = {"x86-64": b"\x90", "arm64": b"\x1f\x20\x03\xd5"}
CALLS = {"x86-64": {(R_X86_64_PLT32, -4), (R_X86_64_PC32, -4)}, "arm64": {(R_AARCH64_CALL26, 0), (R_AARCH64_JUMP26, 0)}}


def _cstr(buf, off):
    end = buf.find(b"\x00", off)
    if not 0 <= off < len(buf) or end < 0:
        raise ValueError(f"no ELF string at offset {off}")
    return buf[off:end].decode("utf-8", errors="replace")


def parse_elf64(data):
    """The sections and symbols of a little-endian ELF64 object or program, for x86-64 or AArch64."""
    if len(data) < 64 or data[:4] != b"\x7fELF":
        raise ValueError("not an ELF binary (missing 0x7fELF header)")
    if data[4] != 2 or data[5] != 1:
        raise ValueError(f"only little-endian ELF64 is supported (class={data[4]}, data={data[5]})")
    (kind, machine, _, entry, _, shoff, _, _, _, _, shentsize, shnum, shstrndx) = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    if kind not in (1, 2):
        raise ValueError(f"expected an ELF object (type 1) or program (type 2), got type {kind}")
    target = {EM_X86_64: "x86-64", EM_AARCH64: "arm64"}.get(machine)
    if target is None:
        raise ValueError(f"unsupported ELF machine {machine} (supported: x86-64=62, arm64=183)")
    if shentsize != 64 or shnum == 0 or shoff + 64 * shnum > len(data) or shstrndx >= shnum:
        raise ValueError("malformed ELF section header table")

    keys = ("sh_name", "type", "flags", "addr", "offset", "size", "link", "info", "align", "entsize")
    sections = [dict(zip(keys, struct.unpack_from("<IIQQQQIIQQ", data, shoff + 64 * i)), idx=i) for i in range(shnum)]
    for s in sections:
        if s["type"] != 8 and s["offset"] + s["size"] > len(data):
            raise ValueError(f"ELF section {s['idx']} extends past end of file")
        s["body"] = b"" if s["type"] == 8 else data[s["offset"]:s["offset"] + s["size"]]
    by_name = {}
    for s in sections:
        s["name"] = _cstr(sections[shstrndx]["body"], s["sh_name"]) if s["idx"] else ""
        if s["name"]:
            by_name.setdefault(s["name"], []).append(s)

    symtabs = [s for s in sections if s["type"] == SHT_SYMTAB]
    if len(symtabs) > 1:
        raise ValueError(f"multiple ELF SHT_SYMTAB sections ({len(symtabs)}) are forbidden")
    symbols = []
    for table in symtabs:
        if table["link"] >= len(sections) or table["size"] % 24:
            raise ValueError("malformed ELF symbol table")
        for pos in range(0, table["size"], 24):
            name, info, other, shndx, value, size = struct.unpack_from("<IBBHQQ", table["body"], pos)
            symbols.append({"index": pos // 24, "name": _cstr(sections[table["link"]]["body"], name) if name else "", "bind": info >> 4,
                            "type": info & 15, "other": other, "shndx": shndx, "value": value, "size": size})
    return {"type": kind, "machine": machine, "target": target, "entry": entry, "shstrndx": shstrndx,
            "symtab_idx": symtabs[0]["idx"] if symtabs else -1, "sections": sections, "by_name": by_name, "symbols": symbols}


@dataclass(frozen=True)
class Function:
    name: str
    code: bytes                 # with zeros where a call says how far
    calls: tuple = ()           # of each call: where it says how far, and the function called

    def renamed(self, names):
        return Function(names.get(self.name, self.name), self.code, tuple((at, names.get(f, f)) for at, f in self.calls))


@dataclass(frozen=True)
class File:
    target: str
    functions: tuple            # each after those that it calls; the last is the one that is exported
    contract: bytes = b""
    proof: bytes = b""

    @property
    def needs(self):
        """The functions that are called and are not there."""
        own = {f.name for f in self.functions}
        return tuple(dict.fromkeys(name for f in self.functions for _, name in f.calls if name not in own))

    def function(self, name):
        """The function with this name."""
        for f in self.functions:
            if f.name == name:
                return f
        raise ValueError(f"no function `{name}` in the file")

    @property
    def is_program(self):
        """The system can start it."""
        return self.functions[-1].name == "_start" and not self.needs

    @classmethod
    def of(cls, data):
        """The parts of a file, or of what an assembler made. (In a program the calls stay in place, and are not listed.)"""
        elf = parse_elf64(data)
        text, = elf["by_name"].get(".text") or [None]
        if not text or not text["size"]:
            raise ValueError("an ELF file without code")
        if extra := [s["name"] for s in elf["sections"] if s["flags"] & SHF_ALLOC and s["size"] and s is not text]:
            raise ValueError(f"an ELF file with data beside its code: {', '.join(extra)}")
        at = lambda s: s["value"] - text["addr"]
        there = sorted((at(s), s["size"] or text["size"] - at(s), s["name"]) for s in elf["symbols"]
                       if s["shndx"] == text["idx"] and s["name"] and not s["name"].startswith("$") and s["type"] in (0, STT_FUNC))
        if not there:
            raise ValueError("an ELF file whose code has no name")
        calls = {name: [] for _, _, name in there}
        for s in elf["sections"]:
            if s["type"] == SHT_RELA and s["info"] == text["idx"]:
                for place, kind, k, add in struct.iter_unpack("<QIIq", s["body"]):
                    start, name = next(((start, name) for start, size, name in there if start <= place <= start + size - 4), (0, None))
                    if name is None or k >= len(elf["symbols"]) or (kind, add) not in CALLS[elf["target"]]:
                        raise ValueError(f"a relocation at +{place} that is no call")
                    calls[name].append((place - start, elf["symbols"][k]["name"]))
        body = lambda name: elf["by_name"].get(name, [{"body": b""}])[0]["body"]
        return cls(elf["target"], tuple(Function(name, text["body"][start:start + size], tuple(calls[name])) for start, size, name in there),
                   body(CONTRACT_SECTION), body(PROOF_SECTION))

    def _code(self):
        """The code: every function starts at a multiple of 16. And where each starts, and each call: (place, the word there, function)."""
        text, starts = bytearray(), {}
        for f in self.functions:
            text += NOP[self.target] * (-len(text) % 16 // len(NOP[self.target]))
            if f.name in starts:
                raise ValueError(f"two functions are called `{f.name}`")
            starts[f.name] = len(text)
            text += f.code
        return text, starts, [(starts[f.name] + at, *struct.unpack_from("<I", f.code, at), name) for f in self.functions for at, name in f.calls]

    def placed(self):
        """The code with every call in place, and where the exported function starts; of a file that requires nothing."""
        text, starts, calls = self._code()
        for at, word, name in calls:
            ahead = starts[name] - at
            struct.pack_into("<I", text, at, word | ahead >> 2 & 0x3FFFFFF if self.target == "arm64" else ahead - 4 & 0xFFFFFFFF)
        return bytes(text), starts[self.functions[-1].name]

    def bytes(self):
        """The one file with these parts."""
        arm = self.target == "arm64"
        text, starts, calls = self._code()
        needs = self.needs
        number = {name: k for k, name in enumerate([*starts, *needs], 1)}
        relocations = b""
        if self.is_program:
            text, _ = self.placed()
        else:
            for at, word, name in calls:                    # on AArch64 a jump to a function has another kind than a call
                kind, add = (R_X86_64_PLT32, -4) if not arm else (R_AARCH64_CALL26 if word >> 26 == 0b100101 else R_AARCH64_JUMP26, 0)
                relocations += struct.pack("<QIIq", at, kind, number[name], add)

        base = CODE if self.is_program else 0
        strings, at = _strings(number)
        symbols = bytes(24)
        for f in self.functions:
            symbols += struct.pack("<IBBHQQ", at[f.name], 0x12 if f is self.functions[-1] else 0x02, 0, 1, base + starts[f.name], len(f.code))
        for name in needs:
            symbols += struct.pack("<IBBHQQ", at[name], 0x10, 0, 0, 0, 0)

        # name, type, flags, address, link, info, alignment, size of an entry, bytes
        sections = [(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, base, 0, 0, 16, 0, bytes(text))]
        if not self.is_program:
            sections.append((".note.GNU-stack", SHT_PROGBITS, 0, 0, 0, 0, 1, 0, b""))
        symtab = len(sections) + 1 + bool(relocations)
        if relocations:
            sections.append((".rela.text", SHT_RELA, 0x40, 0, symtab, 1, 8, 24, relocations))
        names, at = _strings([s[0] for s in sections] + [".symtab", ".strtab", ".shstrtab", CONTRACT_SECTION, PROOF_SECTION])
        sections += [(".symtab", SHT_SYMTAB, 0, 0, symtab + 1, len(self.functions), 8, 24, symbols),
                     (".strtab", SHT_STRTAB, 0, 0, 0, 0, 1, 0, strings), (".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 1, 0, names),
                     (CONTRACT_SECTION, SHT_PROGBITS, 0, 0, 0, 0, 1, 0, self.contract), (PROOF_SECTION, SHT_PROGBITS, 0, 0, 0, 0, 1, 0, self.proof)]

        out, headers = bytearray(PAGE if self.is_program else 64), bytes(64)
        for name, kind, flags, address, link, info, align, entry, body in sections:
            out += bytes(-len(out) % align)
            headers += struct.pack("<IIQQQQIIQQ", at[name], kind, flags, address, len(out), len(body), link, info, align, entry)
            out += body
        out += bytes(-len(out) % 8)
        entry, kind, segments, each = (base + starts["_start"], 2, 3, 56) if self.is_program else (0, 1, 0, 0)
        head = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack(
            "<HHIQQQIHHHHHH", kind, EM_AARCH64 if arm else EM_X86_64, 1, entry, 64 if segments else 0, len(out), 0, 64, each, segments, 64,
            len(sections) + 1, symtab + 2)
        if segments:                                        # the first page, to read; the code, to read and to run; a stack that is not to run
            for kind, flags, place, address, size, unit in ((1, 4, 0, CODE - PAGE, PAGE, PAGE), (1, 5, PAGE, CODE, len(text), PAGE), (0x6474E551, 6, 0, 0, 0, 16)):
                head += struct.pack("<IIQQQQQQ", kind, flags, place, address, address, size, size, unit)
        out[:len(head)] = head
        return bytes(out) + headers

    def with_proof(self, *lines):
        return replace(self, proof="".join(line + "\n" for line in lines).encode())


def _strings(names):
    """Each name closed by a zero, after a first zero; and where each starts."""
    out, at = b"\0", {}
    for name in names:
        at[name] = len(out)
        out += name.encode() + b"\0"
    return out, at


def difference(data):
    """Where an object departs from the one that Ode writes for its parts, if it does. (Of a program only a verifier can say: the calls have to be found first.)"""
    file = File.of(data)
    if parse_elf64(data)["type"] == 2:
        return None
    want = file.bytes()
    if want == data:
        return None
    for keys in (("name", "type", "flags"), ("name", "addr", "size", "link", "info", "align", "entsize")):
        for i, pair in enumerate(itertools.zip_longest(parse_elf64(data)["sections"], parse_elf64(want)["sections"])):
            a, b = ("absent" if s is None else ", ".join(f"{k} {s[k]:#x}" if k != "name" else f"`{s[k]}`" for k in keys) for s in pair)
            if a != b:
                return f"section {i} is {a}, where Ode writes {b}"
    at = next((i for i, (a, b) in enumerate(zip(data, want)) if a != b), min(len(data), len(want)))
    return f"the files differ from byte {at} on"


def called(data):
    """The functions that an object calls, in order of first call."""
    return list(dict.fromkeys(name for f in File.of(data).functions for _, name in f.calls))


def contract_of(data):
    """The contract in a file."""
    return File.of(data).contract


def proof_of(path):
    """The proof section of a file."""
    with open(path, "rb") as f:
        return File.of(f.read()).proof


def publish(path, data, *, mode=0o666):
    """Puts a whole file at a path, or leaves what was there. `mode`: what others may do with it, as far as the `umask` lets them."""
    folder = os.path.dirname(path) or os.curdir
    os.makedirs(folder, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder, prefix=".ode-") as tmp:
        part = os.path.join(tmp, "whole")
        with os.fdopen(os.open(part, os.O_WRONLY | os.O_CREAT, mode), "wb") as f:
            f.write(data)
        os.replace(part, path)
