"""Files that `elf_gate` and `exec_gate` have to refuse: each is a good one with one fault, of a kind that they are there to find."""
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lang"))
import delivered


def half(v): return struct.pack("<H", v)
def word(v): return struct.pack("<I", v)
def long(v): return struct.pack("<Q", v)


def another(cid):
    """An ID that differs in one letter."""
    return ("b" if cid[0] != "b" else "c") + cid[1:]


def patched(raw, at, data):
    return raw[:at] + data + raw[at + len(data):]


def with_section(raw, name, kind, flags, body, link=0, info=0, entry=0):
    """The file with one more section; the names and the headers of the sections are written again behind it."""
    out = bytearray(raw)
    shoff, count, names = struct.unpack_from("<Q", out, 40)[0], *struct.unpack_from("<HH", out, 60)
    headers = bytearray(out[shoff:shoff + 64 * count])
    at, size = struct.unpack_from("<QQ", headers, 64 * names + 24)
    strings = bytes(out[at:at + size]) + name + b"\0"
    out += bytes(-len(out) % 8)
    headers += struct.pack("<IIQQQQIIQQ", size, kind, flags, 0, len(out), len(body), link, info, 1, entry)
    out += body
    struct.pack_into("<QQ", headers, 64 * names + 24, len(out), len(strings))
    out += strings
    out += bytes(-len(out) % 8)
    struct.pack_into("<Q", out, 40, len(out))
    struct.pack_into("<H", out, 60, count + 1)
    return bytes(out + headers)


def with_segment(raw, kind, flags, at, address, size):
    """The program with one more segment; the headers of the segments are written again at its end."""
    out = bytearray(raw)
    phoff, count = struct.unpack_from("<Q", out, 32)[0], struct.unpack_from("<H", out, 56)[0]
    headers = out[phoff:phoff + 56 * count] + struct.pack("<IIQQQQQQ", kind, flags, at, address, address, size, size, 4096)
    out += bytes(-len(out) % 8)
    struct.pack_into("<Q", out, 32, len(out))
    struct.pack_into("<H", out, 56, count + 1)
    return bytes(out + headers)


def places(raw):
    """Of an ELF file: its sections by name; the place of a field in the header of a section, and in a symbol; and the names of the symbols, each with its
    place among the strings."""
    elf = delivered.parse_elf64(raw)
    sections, shoff = {name: s for name, (s, *_) in elf["by_name"].items()}, struct.unpack_from("<Q", raw, 40)[0]
    symbol = lambda k, field: sections[".symtab"]["offset"] + 24 * k + field
    return (sections, lambda name, field: shoff + 64 * sections[name]["idx"] + field, symbol,
            [(struct.unpack_from("<I", raw, symbol(k, 0))[0], s["name"]) for k, s in enumerate(elf["symbols"])])


def of_the_head(raw):
    """What both refuse in the first 64 bytes: (what is wrong, the place, other bytes)."""
    return [("magic", 0, b"\x7fELX"), ("32 bits", 4, b"\x01"), ("big-endian", 5, b"\x02"), ("version", 6, b"\x02"), ("a library", 16, half(3)), ("machine", 18, half(3)),
            ("size of the head", 52, half(60)), ("size of a section's header", 58, half(60)), ("one section", 60, half(1)), ("no names of sections", 62, half(0)),
            ("section 0 has a kind", struct.unpack_from("<Q", raw, 40)[0] + 4, word(1))]


def of_the_sections(raw):
    """What both refuse when a section is added: (what is wrong, the arguments of `with_section`)."""
    return [("run before, by kind", (b".other", 14, 0, bytes(8))), ("run after, by kind", (b".other", 15, 0, bytes(8))), ("run before, by name", (b".init", 1, 0, b"\x90")),
            ("run before, by a longer name", (b".init_array.0", 1, 0, bytes(8))), ("run before, by an old name", (b".ctors", 1, 0, bytes(8))),
            ("more code", (b".sneaky", 1, 6, b"\x90")), ("two contracts", (b".accord", 1, 0, b"x"))]


def objects(raw, cid):
    """From an object that calls functions of its own and has the contract `cid`: (what is wrong, the file, the ID that is asked for)."""
    sections, section, symbol, names = places(raw)
    contract, relocations = sections[".accord"], sections[".rela.text"]["offset"]
    exported, own = sections[".symtab"]["info"], 1
    strings = sections[".strtab"]["offset"]
    for what, offset, data in (
            *of_the_head(raw), ("a program", 16, half(2)), ("65 sections", 60, half(65)), ("headers behind the end", 40, long(len(raw))),
            ("names of sections of another kind", section(".shstrtab", 4), word(1)), ("code that may be written", section(".text", 8), long(7)),
            ("a contract that is loaded", section(".accord", 8), long(2)), ("a contract over 1 MiB", section(".accord", 32), long(1048577)),
            ("a symbol from elsewhere", symbol(own, 6), half(0)), ("two functions for others", symbol(own, 4), b"\x12"), ("a function that gives way", symbol(exported, 4), b"\x22"),
            ("another name", strings + names[exported][0] + 7, another(cid).encode()), ("changes of another form", section(".rela.text", 4), word(9)),
            ("a change of another kind", relocations + 8, word(1)), ("another contract", contract["offset"], bytes([raw[contract["offset"]] ^ 1])),
            ("no contract", sections[".shstrtab"]["offset"] + struct.unpack_from("<I", raw, section(".accord", 0))[0], b".others"),
            ("no proof", sections[".shstrtab"]["offset"] + struct.unpack_from("<I", raw, section(".accord.proof", 0))[0], b".another.name")):
        yield what, patched(raw, offset, data), cid
    yield "an empty file", b"", cid
    yield "63 bytes", raw[:63], cid
    for what, args in of_the_sections(raw):
        yield what, with_section(raw, *args), cid
    yield "another ID", raw, another(cid)
    yield "the ID in capitals", raw, cid.upper()


def programs(raw, cid):
    """From a program with the contract `cid`: (what is wrong, the file, the ID that is asked for)."""
    sections, section, symbol, names = places(raw)
    text, contract, phoff = sections[".text"], sections[".accord"], struct.unpack_from("<Q", raw, 32)[0]
    segments = [struct.unpack_from("<IIQQQQQQ", raw, phoff + 56 * k) for k in range(struct.unpack_from("<H", raw, 56)[0])]
    code, stack = next(k for k, s in enumerate(segments) if s[:2] == (1, 5)), next(k for k, s in enumerate(segments) if s[0] == 0x6474E551)
    _, _, where, address, _, _, size, _ = segments[code]
    segment, entry = lambda k, field: phoff + 56 * k + field, struct.unpack_from("<Q", raw, 24)[0]
    start, = (k for k, (_, name) in enumerate(names) if name == "_start")
    other = 1 if start != 1 else 2
    for what, offset, data in (
            *of_the_head(raw), ("an object", 16, half(1)), ("size of a segment's header", 54, half(52)), ("one segment", 56, half(1)),
            ("code to write", segment(code, 4), word(7)), ("no code to run", segment(code, 4), word(6)), ("a stack to run", segment(stack, 4), word(7)), ("no stack", segment(stack, 0), word(0)),
            ("more in memory than in the file", segment(code, 40), long(size + 16)), ("half a page off", segment(code, 16), long(address + 1)), ("beyond 48 bits", segment(code, 16), long((1 << 48) + 4096)),
            ("the code is elsewhere in memory", section(".text", 16), long(text["addr"] + 4096)), ("the code is elsewhere in the file", section(".text", 24), long(text["offset"] + 1)),
            ("less code than is loaded", section(".text", 32), long(text["size"] - 1)), ("code that may be written", section(".text", 8), long(7)),
            ("a contract that is loaded", section(".accord", 8), long(2)), ("a proof that is loaded", section(".accord.proof", 8), long(2)),
            ("symbol 0 has a name", symbol(0, 0), word(1)), ("a symbol from elsewhere", symbol(other, 6), half(0)), ("another start", 24, long(entry + 1)),
            ("_start is empty", symbol(start, 16), long(0)), ("two are called _start", symbol(other, 0), word(names[start][0])),
            ("another contract", contract["offset"], bytes([raw[contract["offset"]] ^ 1]))):
        yield what, patched(raw, offset, data), cid
    yield "63 bytes", raw[:63], cid
    for what, args in (("an interpreter", (3, 4, 0, 0x400000, 16)), ("a dynamic segment", (2, 4, 0, 0x400000, 16)), ("code in two segments", (1, 5, where, address + 0x100000, 16)),
                       ("two segments in one place", (1, 4, where, address, 16))):
        yield what, with_segment(raw, *args), cid
    for what, args in (*of_the_sections(raw), ("changes to the code", (b".rela.text", 4, 0, bytes(24), sections[".symtab"]["idx"], text["idx"], 24)),
                       ("changes to the contract", (b".rel.acc", 9, 0, bytes(16), sections[".symtab"]["idx"], contract["idx"], 16))):
        yield what, with_section(raw, *args), cid
    yield "another ID", raw, another(cid)
    yield "the ID in capitals", raw, cid.upper()
