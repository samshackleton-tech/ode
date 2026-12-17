"""Check native Ode entries without compiling, linking or running the recipient's file.

For a Rust archive, check the placements against the original ELF objects
inside that same snapshot. An x86-64 Linux executable with symbols can
also carry the whole delivery. Neither check proves the surrounding Rust.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

CRATE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CRATE.parent/'lang'))
import ode_audit
import ode_canon
import ode_link
import kdecode


def section(data, off, size):
    if off < 0 or off + size > len(data):
        raise ValueError('part of an object lies outside the member')
    return data[off:off+size]


def apple(unit):
    """Read the AArch64 Mach-O object emitted by the build. Return the
    envelope and, for each Ode definition, the entire text section,
    entry position and ranges subject to relocation.
    """
    magic, cpu, _, kind, count, length = struct.unpack_from('<6I', unit)
    if (magic, cpu, kind) != (0xfeedfacf, 0x100000c, 1):
        raise ValueError('expected a little-endian arm64 Mach-O object')
    commands = section(unit, 32, length)
    sections, tables, packets = [None], [], []
    for _ in range(count):
        op, size = struct.unpack_from('<II', commands)
        if size < 8:
            raise ValueError('short load command')
        command = section(commands, 0, size)
        commands = commands[size:]
        if op == 0x19:  # LC_SEGMENT_64
            n, = struct.unpack_from('<I', command, 64)
            for i in range(n):
                name, seg, addr, nbytes, pos, _, rel, nrel = struct.unpack_from('<16s16sQQIIII', command, 72+80*i)
                tag = (seg.rstrip(b'\0'), name.rstrip(b'\0'))
                sections.append((tag, addr, nbytes, pos, rel, nrel))
                if tag == (b'__DATA_CONST', b'__ode'):
                    if nrel:
                        raise ValueError('relocations in the Ode archive')
                    packets.append(section(unit, pos, nbytes))
        elif op == 2:  # LC_SYMTAB
            tables.append(struct.unpack_from('<4I', command, 8))
    if commands or len(tables) != 1:
        raise ValueError('expected one symbol table and complete commands')
    offset, nsyms, start, length = tables[0]
    strings = section(unit, start, length)
    symbols = []
    for at, ty, idx, _, value in struct.iter_unpack('<IBBHQ', section(unit, offset, nsyms*16)):
        if not at or ty & 0xe0 or ty & 0x0e != 0x0e:
            continue
        name = strings[at:strings.index(b'\0', at)]
        if not name.startswith(b'_ode_'):
            continue
        if not 0 < idx < len(sections):
            raise ValueError('missing code section')
        tag, addr, nbytes, pos, rel, nrel = sections[idx]
        if tag != (b'__TEXT', b'__text') or not addr <= value < addr+nbytes:
            raise ValueError('expected the kernel in the text section')
        code = section(unit, pos, nbytes)
        sites = [(r, r + (1 << ((info >> 25) & 3)))
                 for r, info in struct.iter_unpack('<II', section(unit, rel, nrel*8))]
        symbols.append((name[1:].decode('ascii'), code, value-addr, sites))
    return packets, symbols


def linux(unit, arch):
    """Read the Rust object, not the Ode objects embedded in it. Each
    placed section has settled local calls and no relocation of its own.
    """
    obj = ode_audit.parse_elf64(unit)
    if obj['target'] != arch.replace('_', '-'):
        raise ValueError('Rust object for a different processor')
    packets, symbols = [], []
    relocated = {s['info'] for s in obj['sections'] if s['type'] in (ode_audit.SHT_RELA, ode_audit.SHT_REL)}
    for sec in obj['by_name'].get('.ode.objects', []):
        if sec['type'] != ode_audit.SHT_PROGBITS or sec['flags'] or sec['idx'] in relocated:
            raise ValueError('expected a data-only evidence section without relocations')
        packets.append(sec['body'])
    for sym in obj['symbols']:
        name, idx = sym['name'], sym['shndx']
        if not idx or not name.startswith('ode_'):
            continue
        if idx >= len(obj['sections']) or sym['type'] != ode_audit.STT_FUNC or sym['bind'] != ode_audit.STB_GLOBAL:
            raise ValueError('expected an Ode function in an ELF section')
        sec = obj['sections'][idx]
        if (sec['type'] != ode_audit.SHT_PROGBITS or not sec['name'].startswith('.text.ode_') or
                sec['flags'] != (ode_audit.SHF_ALLOC | ode_audit.SHF_EXECINSTR) or idx in relocated):
            raise ValueError('expected settled ELF code without relocations')
        symbols.append((name, sec['body'], sym['value'], []))
    return packets, symbols


def delivery(archive, arch, placed=None):
    needs = ode_link.orders(CRATE/'kernels'/'orders'/arch)
    # Match placement first so a changed image stops before proof replay.
    # Then replay every member of the same archive against the buyer's orders.
    if placed is not None:
        code = {name: (text, entry, sites) for name, text, entry, sites in placed}
        if code.keys() != needs.keys() or len(code) != len(placed):
            raise ValueError('kernel symbols differ from the contract set')
    images = {}
    for raw in ode_link.members(archive):
        elf = ode_audit.parse_elf64(raw)
        name, = [s['name'] for s in elf['symbols'] if s['bind'] == ode_audit.STB_GLOBAL]
        if name not in needs or name in images:
            raise ValueError('different or repeated kernel in the embedded archive')
        expected, offset = ode_link.local_text(raw, name)
        if placed is not None:
            text, entry, sites = code[name]
            start = entry - offset
            if (section(text, start, len(expected)) != expected
                    or any(lo < start+len(expected) and start < hi for lo, hi in sites)):
                raise ValueError(f'kernel evidence: {name}: placed bytes or relocations differ from the Ode object')
        images[name] = dict(offset=offset, size=len(expected), sha256=sha256(expected).hexdigest())
    result = ode_link.audit(archive, needs, verifier='both')
    if result['verdict'] != 'shown' or result['target'] != arch.replace('_', '-'):
        raise ValueError('kernel evidence refused: '+str(result['errors']))
    for row in result['members']:
        row['image'] = images[ode_canon.ode_symbol(row['contract_b32'])]
    return result


def inspect(snapshot, arch):
    packets, placed = [], []
    with tempfile.TemporaryDirectory() as tmp:
        rlib = Path(tmp)/'input.rlib'
        rlib.write_bytes(snapshot)
        names = subprocess.check_output(['ar', 't', rlib], text=True).splitlines()
        if len(set(names)) != len(names):
            raise ValueError('duplicate member name')
        for name in names:
            if not name.endswith('.o'):
                continue
            unit = subprocess.check_output(['ar', 'p', rlib, name])
            if unit.startswith(b'\x7fELF'):
                data, functions = linux(unit, arch)
            elif arch == 'arm64':
                data, functions = apple(unit)
            else:
                raise ValueError('expected an ELF object')
            packets.extend(data)
            placed.extend(functions)
    if len(packets) != 1:
        raise ValueError('expected one embedded archive of proof-carrying objects')
    archive, = packets
    return archive, delivery(archive, arch, placed)


def embedded(elf):
    if elf.type not in (2, 3):
        raise ValueError('expected a linked ELF executable')
    sections = [s for s in elf.sections if s['name'] == '.ode.objects']
    if len(sections) != 1 or sections[0]['type'] != ode_audit.SHT_PROGBITS or sections[0]['flags']:
        raise ValueError('expected one evidence section outside the loaded image')
    start = sections[0]['off']
    end = start + sections[0]['size']
    if any(s['type'] == 1 and s['off'] < end and start < s['off'] + s['filesz'] for s in elf.segments):
        raise ValueError('the evidence overlaps a load segment')
    return elf.bytes_of('.ode.objects')


def linked_x86(binary, receipt):
    """Compare every image at the actual symbol, including shared helpers."""
    if receipt['target'] != 'x86-64' or receipt['verdict'] != 'shown' or not receipt['members']:
        raise ValueError('expected an x86-64 library receipt')
    elf = kdecode.Elf(binary)
    if ode_canon.blake3_b32(embedded(elf)) != receipt['binary_b32']:
        raise ValueError('linked evidence differs from the checked library')
    mapped = kdecode.Settled(elf)
    functions = {(s['name'], s['value']) for s in elf.symbols
                 if s['type'] == ode_audit.STT_FUNC and 0 < s['shndx'] < len(elf.sections)}
    addresses = {}
    for row in receipt['members']:
        name = ode_canon.ode_symbol(row['contract_b32'])
        if name not in mapped.at or (name, mapped.lo + mapped.at[name]) not in functions:
            raise ValueError(f'missing linked symbol {name}')
        image = row['image']
        first = mapped.at[name] - image['offset']
        end = first + image['size']
        if not mapped.runs(first, end) or sha256(mapped.image[first:end]).hexdigest() != image['sha256']:
            raise ValueError(f'{name}: linked text differs from the checked library')
        addresses[name] = mapped.lo + mapped.at[name]
    return addresses


def linked_delivery(binary):
    """No library or producer files: the program carries the objects."""
    archive = embedded(kdecode.Elf(binary))
    result = delivery(archive, 'x86_64')
    return archive, result, linked_x86(binary, result)


def selected(archive, result, cid):
    """Member numbers depend on the sender's order; the requested ID does not."""
    for row, raw in zip(result['members'], ode_link.members(archive), strict=True):
        if row['contract_b32'] == cid:
            return raw
    raise ValueError(f'no member for contract {cid}')


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('file', type=Path, help='Rust archive or Linux x86-64 executable with symbols')
    p.add_argument('--target', choices=('arm64','x86_64'), required=True)
    p.add_argument('--out', type=Path, help='save the checked Unix archive, or one member with --object')
    p.add_argument('--object', metavar='ID', help='save just the ELF object for this full contract ID')
    p.add_argument('--linked', type=Path, help='also compare every kernel in a Linux x86-64 executable with symbols')
    args = p.parse_args()
    if args.object is not None and not args.out:
        p.error('--object needs an --out file')
    snapshot = args.file.read_bytes()
    placed = None
    if snapshot.startswith(b'\x7fELF'):
        if args.target != 'x86_64' or args.linked:
            p.error('supply one Linux executable with --target x86_64')
        archive, result, placed = linked_delivery(snapshot)
    else:
        archive, result = inspect(snapshot, args.target)
        if args.linked:
            placed = linked_x86(args.linked.read_bytes(), result)
    for row in result['members']:
        cov = row['coverage']
        print(row['contract_b32'], cov['functions'], 'function(s),', cov['instructions'], 'instructions,', cov['text_bytes'], 'bytes')
        duties = row['obligations']
        print('  needs:', ', '.join(duties['needs']) or 'none', ' stack:', duties['stack'],
              ' trace:', duties['trace'] or 'none')
        for req in duties['requires']:
            print('  requires:', req)
    if placed is not None:
        print(f'Matched {len(placed)} complete images at their linked entries.')
    if args.out:
        data = archive if args.object is None else selected(archive, result, args.object)
        with args.out.open('xb') as f:
            f.write(data)
    print('Ode kernels only: shown by both verifiers. Rust code is outside this proof.')


if __name__ == '__main__':
    main()
