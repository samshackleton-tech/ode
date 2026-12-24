"""For tests: files that differ from what Ode writes, in one thing."""
from dataclasses import replace
from pathlib import Path
import struct

from delivered import File, parse_elf64


def rebuild(elf):
    """The bytes of an object with these sections, as `parse_elf64` gives them."""
    blob, headers = bytearray(64), bytes(64)
    for s in elf['sections'][1:]:
        blob += bytes(-len(blob) % max(s['align'], 1))
        headers += struct.pack('<IIQQQQIIQQ', s['sh_name'], s['type'], s['flags'], s['addr'], len(blob),
                               len(s['body']) if s['type'] != 8 else s['size'], s['link'], s['info'], s['align'], s['entsize'])
        blob += s['body']
    blob += bytes(-len(blob) % 8)
    blob[:64] = b'\x7fELF\x02\x01\x01' + bytes(9) + struct.pack(
        '<HHIQQQIHHHHHH', 1, elf['machine'], 1, 0, 0, len(blob), 0, 64, 0, 0, 64, len(elf['sections']), elf['shstrndx'])
    return bytes(blob) + headers


def with_section(blob, name, body, kind=1, flags=0, align=1):
    """The object with one more section."""
    elf = parse_elf64(blob)
    names = elf['sections'][elf['shstrndx']]
    elf['sections'].append({'sh_name': len(names['body']), 'type': kind, 'flags': flags, 'addr': 0, 'size': len(body), 'link': 0, 'info': 0,
                            'align': align, 'entsize': 0, 'body': body})
    names['body'] += name.encode() + b'\0'
    return rebuild(elf)


def changed(blob, **fields):
    """The object with its proof section changed."""
    elf = parse_elf64(blob)
    elf['by_name']['.accord.proof'][0].update(fields)
    return rebuild(elf)


def rebound(blob, symbol, order):
    """The object with another contract, and its proof said to be of that one: never with other instructions."""
    file, new = File.of(blob), order['symbol']
    return replace(file, functions=tuple(f.renamed({symbol: new}) for f in file.functions), contract=order['canonical'].encode(),
                   proof=file.proof.replace(symbol.encode(), new.encode())).bytes()


def put_proof(obj, evidence):
    Path(obj).write_bytes(changed(Path(obj).read_bytes(), body=evidence))
