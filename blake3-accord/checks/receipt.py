"""Inspect a Rust archive without compiling, linking or running it.

Only the native Ode functions are in scope. On ELF the original objects
are archive members. On Apple Silicon check the code at the Mach-O symbols
against the proof-carrying originals inside the *same* archive snapshot.
"""
from argparse import ArgumentParser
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


def section(data, off, size):
    if off + size > len(data):
        raise ValueError('part of an object lies outside the member')
    return data[off:off+size]


def apple(unit):
    """Read the AArch64 Mach-O object emitted by the build. Return the
    envelope and, for each Ode definition, the code from its symbol to
    the end of its section, together with the relocation sites.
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
        sites = [r for r, _ in struct.iter_unpack('<II', section(unit, rel, nrel*8))]
        symbols.append((name[1:].decode('ascii'), code, value-addr, sites))
    return packets, symbols


def inspect(snapshot, arch):
    needs = ode_link.orders(CRATE/'kernels'/'orders'/arch)
    with tempfile.TemporaryDirectory() as tmp:
        rlib = Path(tmp)/'input.rlib'
        rlib.write_bytes(snapshot)
        names = subprocess.check_output(['ar', 't', rlib], text=True).splitlines()
        if len(set(names)) != len(names):
            raise ValueError('duplicate member name')
        objects, packets, placed = [], [], []
        for name in names:
            if not name.endswith('.o'):
                continue
            unit = subprocess.check_output(['ar', 'p', rlib, name])
            if unit.startswith(b'\x7fELF'):
                elf = ode_audit.parse_elf64(unit)
                if '.ode.ocl' in elf['by_name']:
                    objects.append(unit)
                elif any(s['name'] in needs and s['shndx'] for s in elf['symbols']):
                    raise ValueError('kernel defined without a contract')
            else:
                data, functions = apple(unit)
                packets.extend(data)
                placed.extend(functions)
    if packets or placed:
        if objects or len(packets) != 1 or arch != 'arm64':
            raise ValueError('expected one original archive in the Apple object')
        archive, = packets
    else:
        archive = ode_link.archive(objects)
    result = ode_link.audit(archive, needs, verifier='both')
    if result['verdict'] != 'shown' or result['target'] != arch.replace('_','-'):
        raise ValueError('kernel evidence refused: '+str(result['errors']))
    if packets:
        code = {name:(text, start, sites) for name,text,start,sites in placed}
        if code.keys() != needs.keys() or len(code) != len(placed):
            raise ValueError('kernel symbols differ from the contract set')
        for result_row, raw in zip(result['members'], ode_link.members(archive), strict=True):
            name = ode_canon.ode_symbol(result_row['contract_b32'])
            text, start, sites = code[name]
            expected = ode_audit.parse_elf64(raw)['by_name']['.text'][0]['body']
            if section(text, start, len(expected)) != expected or any(start <= i < start+len(expected) for i in sites):
                raise ValueError(f'{name}: Mach-O bytes or relocations differ from the Ode object')
    return archive, result


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('rlib', type=Path)
    p.add_argument('--target', choices=('arm64','x86_64'), required=True)
    p.add_argument('--out', type=Path, help='also save the checked kernels as a Unix archive')
    args = p.parse_args()
    archive, result = inspect(args.rlib.read_bytes(), args.target)
    for row in result['members']:
        cov = row['coverage']
        print(row['contract_b32'], cov['instructions'], 'instructions,', cov['text_bytes'], 'bytes')
        duties = row['obligations']
        print('  needs:', ', '.join(duties['needs']) or 'none', ' stack:', duties['stack'])
        for req in duties['requires']:
            print('  requires:', req)
    print('Ode kernels only: shown by both verifiers. Rust code is outside this proof.')
    if args.out:
        with args.out.open('xb') as f:
            f.write(archive)


if __name__ == '__main__':
    main()
