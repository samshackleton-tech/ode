#!/usr/bin/env python3
"""obj: a function of an AArch64 object file, read as instances of the rows of arm64.tab.

    python3 obj.py OBJECT SYMBOL        lists the function's instructions

`read` gives the instructions of the function SYMBOL, one for every four bytes from the symbol's address
to its end (its size in the file's table of names): where each stands, counted from the function's start,
and the decoded instruction as the table's ROW column writes it (word.py). A call is written with the
name of the function called, which the file's relocation at that word gives. Anything this does not know
is refused with the reason (`Stop`): a file that is no AArch64 object file, a word that is no instance of
a row, a relocation that is no call, a call with no relocation."""
import os, struct, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "core")]
import table, word

EM_AARCH64, ET_REL, ET_EXEC = 183, 1, 2
SHT_PROGBITS, SHT_SYMTAB, SHT_RELA, SHF_EXECINSTR = 1, 2, 4, 4
R_AARCH64_JUMP26 = 282
R_AARCH64_CALL26 = 283
MACHINES = {62: "x86-64", EM_AARCH64: "arm64"}


class Stop(Exception):
    """The file or the function is not one this reads."""


def machine(path):
    """What machine an ELF file is for: "x86-64", "arm64", or None."""
    with open(path, "rb") as f: head = f.read(20)
    if len(head) < 20 or head[:4] != b"\x7fELF": return None
    return MACHINES.get(struct.unpack_from("<H", head, 18)[0])


class Elf:
    def __init__(self, path):
        with open(path, "rb") as f: self.b = b = f.read()
        if b[:4] != b"\x7fELF" or b[4] != 2 or b[5] != 1: raise Stop("not a 64-bit ELF file with the lowest byte first")
        kind, mach = struct.unpack_from("<HH", b, 16)
        if mach != EM_AARCH64: raise Stop("not a file for AArch64")
        if kind not in (ET_REL, ET_EXEC): raise Stop("not an AArch64 object or static executable")
        self.kind = kind
        shoff, = struct.unpack_from("<Q", b, 40)
        size, count, names = struct.unpack_from("<HHH", b, 58)
        if size != 64: raise Stop("section headers of a size this does not read")
        self.sections = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * size) for i in range(count)]
        self.names = self.sections[names]

    def text(self, table_section, at):
        start = table_section[4] + at
        end = self.b.index(b"\0", start)
        return self.b[start:end].decode("ascii", "replace")

    def symbols(self):
        """[(name, bind, kind, section, value, size)] of the file's table of names, and the table's number among the sections."""
        for n, s in enumerate(self.sections):
            if s[1] == SHT_SYMTAB:
                strings = self.sections[s[6]]
                out = []
                for k in range(s[5] // 24):
                    name, info, _, shndx, value, size = struct.unpack_from("<IBBHQQ", self.b, s[4] + 24 * k)
                    out.append((self.text(strings, name), info >> 4, info & 15, shndx, value, size))
                return out, n
        raise Stop("no table of names")

    def relocations(self, section, symtab):
        """{where in the section: (kind, the symbol's number, the number added)} of the relocations of that section."""
        out = {}
        for s in self.sections:
            if s[1] == 9 and s[7] == section:
                raise Stop("unsupported SHT_REL relocation section targeting code")
            if s[1] == SHT_RELA and s[7] == section:
                if s[6] != symtab: raise Stop("relocations by another table of names")
                for k in range(s[5] // 24):
                    at, info, add = struct.unpack_from("<QQq", self.b, s[4] + 24 * k)
                    if at in out: raise Stop(f"two relocations at {at:#x}")
                    out[at] = (info & 0xFFFFFFFF, info >> 32, add)
        return out


def place(e, symbol):
    """Where the function `symbol` lies: (its section's number, its offset in the section, its size, where
    its first byte is in the file)."""
    symbols, _ = e.symbols()
    found = [s for s in symbols if s[0] == symbol and s[3] not in (0, 0xFFF1, 0xFFF2)]
    if len(found) != 1: raise Stop(f"{symbol}: {len(found)} definitions in the file")
    _, _, _, shndx, value, size = found[0]
    if shndx >= len(e.sections): raise Stop(f"{symbol}: in no section of the file")
    sec = e.sections[shndx]
    if sec[1] != SHT_PROGBITS or not sec[2] & SHF_EXECINSTR: raise Stop(f"{symbol}: not in a section of code")
    rel_off = value - sec[3] if e.kind == ET_EXEC else value
    if rel_off < 0 or size == 0 or size % 4 or rel_off % 4 or rel_off + size > sec[5]:
        raise Stop(f"{symbol}: its size in the file ({size}) is not that of whole instructions within its section")
    return shndx, rel_off, size, sec[4] + rel_off


def words(obj, symbol):
    """The function's instruction words, each four bytes, and where the first is in the file."""
    e = Elf(obj)
    _, _, size, at = place(e, symbol)
    return [e.b[at + k:at + k + 4] for k in range(0, size, 4)], at


def read_with_needs(obj, symbol, tab=None):
    """[(where, where + 4, the decoded instruction's text, processor feature word or None)] of `symbol`."""
    e = Elf(obj)
    symbols, symtab = e.symbols()
    shndx, value, size, at = place(e, symbol)
    sec_vaddr = e.sections[shndx][3]
    code = e.b[at:at + size]
    relocs = e.relocations(shndx, symtab)
    if e.kind == ET_EXEC and relocs:
        raise Stop("ET_EXEC code section carries relocations")
    # For settled ET_EXEC binaries, map function virtual addresses -> unique symbol name.
    settled_names = {}
    if e.kind == ET_EXEC:
        by_addr = {}
        for nm, sbind, skind, ssh, sval, ssz in symbols:
            if nm and ssh == shndx and sbind in (0, 1, 2) and skind in (0, 2) and ssz > 0:
                by_addr.setdefault(sval, set()).add(nm)
        for vaddr, nms in by_addr.items():
            if len(nms) == 1:
                settled_names[vaddr] = next(iter(nms))
    ways = word.ways(table.read(tab or word.TABLE))
    rows = []
    for at in range(0, size, 4):
        w = code[at:at + 4]
        got = word.decode(ways, w)
        if got is None: raise Stop(f"{symbol}+{at:#x}: {int.from_bytes(w, 'little'):08x} is no instance of a row of the table")
        row, bind = got
        way = next(x for x in ways if x.row is row and word.encode(x, bind) == w)
        rel = relocs.pop(value + at, None)
        if way.late is not None and way.late[0] == "call":
            _, placeholder = way.late
            if e.kind == ET_EXEC:
                raw = bind[placeholder]
                signed_words = raw - (1 << 26) if raw & (1 << 25) else raw
                tgt_va = sec_vaddr + value + at + (signed_words << 2)
                name = settled_names.get(tgt_va)
                if not name:
                    raise Stop(f"{symbol}+{at:#x}: settled call target {tgt_va:#x} is no named function")
                bind = dict(bind); bind[placeholder] = name
            else:
                # a call: the word names no place (its field is zero), and the relocation names the function called
                if rel is None: raise Stop(f"{symbol}+{at:#x}: a call that no relocation gives a function for")
                kind, number, add = rel
                if kind != R_AARCH64_CALL26 or add != 0 or bind[placeholder] != 0: raise Stop(f"{symbol}+{at:#x}: a relocation that is no plain call of a function")
                name, sbind, skind, _, _, _ = symbols[number]
                if not name or sbind not in (0, 1, 2) or skind not in (0, 2) or (sbind == 0 and skind != 2): raise Stop(f"{symbol}+{at:#x}: a call of what is no named function")
                bind = dict(bind); bind[placeholder] = name
        elif way.late is not None and way.late[0] == "pc":
            _, placeholder = way.late
            if e.kind == ET_EXEC:
                target_off = at + bind[placeholder]
                if 0 <= target_off < size and target_off % 4 == 0:
                    bind = dict(bind); bind[placeholder] = target_off
                elif row.name == "b":
                    tgt_va = sec_vaddr + value + at + bind[placeholder]
                    name = settled_names.get(tgt_va)
                    if not name:
                        raise Stop(f"{symbol}+{at:#x}: settled tail branch target {tgt_va:#x} is no named function")
                    bind = dict(bind); bind[placeholder] = name
                else:
                    raise Stop(f"{symbol}+{at:#x}: branch target {target_off:#x} is outside the function")
            elif rel is not None:
                if row.name != "b": raise Stop(f"{symbol}+{at:#x}: a relocation at an internal branch")
                kind, number, add = rel
                if kind != R_AARCH64_JUMP26 or add != 0 or bind[placeholder] != 0: raise Stop(f"{symbol}+{at:#x}: a relocation that is no plain tail branch to a function")
                name, sbind, skind, _, _, _ = symbols[number]
                if not name or sbind not in (0, 1, 2) or skind not in (0, 2) or (sbind == 0 and skind != 2): raise Stop(f"{symbol}+{at:#x}: a tail branch to what is no named function")
                bind = dict(bind); bind[placeholder] = name
            else:
                target_off = at + bind[placeholder]
                if not 0 <= target_off < size or target_off % 4:
                    raise Stop(f"{symbol}+{at:#x}: branch target {target_off:#x} is outside the function")
                bind = dict(bind); bind[placeholder] = target_off
        elif rel is not None: raise Stop(f"{symbol}+{at:#x}: a relocation at an instruction that is no call")
        rows.append((at, at + 4, word.written(row, bind), way.need))
    if any(value <= at < value + size for at in relocs): raise Stop(f"{symbol}: a relocation that is not at an instruction's first byte")
    return rows


def read(obj, symbol, tab=None):
    """[(where, where + 4, the decoded instruction's text)] of the function `symbol` of the object file."""
    return [(a, b, text) for a, b, text, _ in read_with_needs(obj, symbol, tab)]


def called(obj, symbol, tab=None):
    """The functions `symbol` calls (or tail-branches to), by name, in order of first mention."""
    out = []
    for _, _, text in read(obj, symbol, tab):
        parts = text.split()
        if (parts[0] == ".bl" or (parts[0] == ".b" and not parts[1].startswith("0x") and not parts[1].lstrip("-").isdigit())) and parts[1] not in out:
            out.append(parts[1])
    return out


if __name__ == "__main__":
    if len(sys.argv) != 3: raise SystemExit(__doc__)
    try:
        for a, b, text in read(sys.argv[1], sys.argv[2]): print(f"{a:6} {b:6} {text}")
    except Stop as why: raise SystemExit(f"obj: {why}")
