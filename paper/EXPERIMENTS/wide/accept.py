"""Does this one application carry the proof for a whole session?

    ODE_PROOF_CACHE=0 python3 -IB accept.py ARCH CONTRACT_ID LIBRARY.o

Use both application verifiers. Derive the private job for the
additional question from the very same object. Never run the library.
"""
from hashlib import sha256
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/'receipt')]
from receive import CLIENT, LOCAL_NAMES, ROOT, audit, ode_canon, require, statement
from session_order import CID, PARAMETERS, SYMBOL
from commission import WIDE


def layout(elf, arch):
    """Follow the declared sizes, checking the code between the symbols."""
    arm = arch == 'arm64'
    sections = elf['sections']
    names = ['', '.text', '.note.GNU-stack', '.rela.text', '.symtab', '.strtab',
             '.shstrtab', '.ode.ocl', '.ode.proof']
    require([s['name'] for s in sections] == names and elf['shstrndx'] == 6,
            'different section layout')
    flags = [(0,0),(1,6),(1,0),(4,64),(2,0),(3,0),(3,0),(1,0),(1,0)]
    require([(s['type'],s['flags']) for s in sections] == flags, 'different section attributes')
    text, rela, symbols = (sections[i] for i in (1,3,4))
    require(text['align'] == 16 and sections[2]['size'] == 0 and
            (rela['info'],rela['link'],rela['entsize']) == (1,4,24) and
            (symbols['info'],symbols['link'],symbols['entsize']) == (5,5,24), 'different tables')
    table = elf['symbols']
    code = text['body']
    jump = bytes.fromhex('00000014' if arm else 'e900000000')
    nop = bytes.fromhex('1f2003d5' if arm else '90')
    require(len(table) == 6 and code.startswith(jump), 'different entry')
    sizes = [s['size'] for s in table[1:4]]
    expected = [('',0,0,0,0,0,0)]
    end = len(jump)
    for name, size in zip(LOCAL_NAMES,[*sizes,52 if arm else 56],strict=True):
        start = (end+15)//16*16
        require(0 < size <= len(code)-start and size % len(nop) == 0, 'wrong symbol extent')
        require(code[end:start] == nop*((start-end)//len(nop)), 'different padding')
        expected.append((name,0,2,0,1,start,size))
        end = start+size
    expected.append((SYMBOL,1,2,0,1,0,len(jump)))
    fields = ('name','bind','type','other','shndx','value','size')
    require([tuple(s[k] for k in fields) for s in table] == expected, 'different symbols')
    client = table[4]['value']
    require(end == len(code) and sha256(code[client:]).hexdigest() == CLIENT[arch],
            'different caller bytes')
    calls = (16,24,32,36) if arm else (14,26,39,47)
    want = [(0,4,282,0) if arm else (1,4,4,-4)]
    for pc, index in zip(calls, (1,2,2,3), strict=True):
        want.append((client+pc,index,283,0) if arm else (client+pc,index,4,-4))
    got = [(pc, ref >> 32, ref & 0xffffffff, addend)
           for pc, ref, addend in struct.iter_unpack('<QQq', rela['body'])]
    require(got == want, 'different relocations')
    return sizes


def declarations(local):
    """The decoded job omits the parameter and result types of definitions."""
    items = ode_canon.parse_ode2(local).items
    require(len(items) == 7 and local.endswith('\n'+WIDE), 'different local contracts')
    for fn, (name, params) in zip(items[:3],PARAMETERS,strict=True):
        require(isinstance(fn, ode_canon.SpecFnDecl) and fn.name == name and
                not fn.idx_params and not fn.requires and fn.decreases is None and
                tuple(p.name for p in fn.params) == params and
                all(not p.comptime and p.storage is None and ode_canon.format_type(p.ty) == 'nat'
                    for p in fn.params) and ode_canon.format_type(fn.ret_ty) == 'nat',
                'different signature for '+name)


def inspect(work, obj, r, arch, data):
    elf = audit.parse_elf64(data)
    sizes = layout(elf, arch)
    evidence = audit.embedded_proof(elf)
    order, local, raw = audit.split_proof_bundle(evidence)
    require(len(evidence) == r['proof_bytes'] and order == [*LOCAL_NAMES,SYMBOL],
            'different verification order')
    declarations(local)
    require(raw.count(b'\nfor client\nfor ') == 1, 'different caller records')
    full = ode_canon.bind_symbol(r['canonical_ocl'], SYMBOL)+'\n'+local
    rows = statement.statement(full, [(str(obj), name) for name in order])
    require([s[3:] for s in rows if s.startswith('fn ')] == order, 'different call order')
    count = sum(s.startswith('i ') for s in rows)
    cover = r['coverage']
    require(cover['functions'] == 5 and cover['local_helpers'] == 4 and
            cover['instructions'] == count and cover['code_bytes'] == cover['text_bytes'],
            'different coverage')
    statement.write_records(work/'job.statement', rows)
    with (work/'job.records').open('xb') as f:
        f.write(raw)
    engine = HERE/'.lake/build/bin/wide-law'
    p = subprocess.run([engine, ROOT, arch, *map(str,sizes)], cwd=work,
                       text=True, capture_output=True)
    outcomes = {0:'running checksum: shown\n', 2:'running checksum: no proof found\n'}
    require(not p.stderr and p.stdout == outcomes.get(p.returncode),
            p.stderr.strip() or 'entry decision stopped')
    print('application: shown', arch, CID, r['binary_b32'], count, 'instructions')
    print(p.stdout, end='')
    return p.returncode


def accept(arch, cid, data):
    require(os.environ.get('ODE_PROOF_CACHE') == '0', 'set ODE_PROOF_CACHE=0')
    require(arch in CLIENT, 'expected x86_64 or arm64')
    with TemporaryDirectory() as folder:
        work = Path(folder)
        obj = work/'library.o'
        with obj.open('xb') as f:
            f.write(data)
        r = audit.audit_binary(str(obj), expect_contract=cid, verifier='both')
        require(r['verdict'] == 'shown', 'application audit: '+'; '.join(r['errors']))
        engines = r['verifiers']
        require(set(engines) == {'odeverify','verify2'} and
                all(v['ok'] and v['returncode'] == 0 for v in engines.values()), 'audit incomplete')
        target, abi = ('arm64','AAPCS64') if arch == 'arm64' else ('x86-64','SysV AMD64')
        require(r['target'] == target and r['abi'].startswith(abi), 'different target or ABI')
        require(r['contract_b32'] == cid == CID and r['symbol'] == SYMBOL and
                r['binary_b32'] == ode_canon.blake3_b32(data), 'different application')
        return inspect(work, obj, r, arch, data)


if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit('usage: accept.py ARCH CONTRACT_ID LIBRARY.o')
    try:
        with open(sys.argv[3], 'rb') as f:
            data = f.read()
        result = accept(sys.argv[1], sys.argv[2], data)
    except (ValueError, OSError, SystemExit) as error:
        print('stopped:', error, file=sys.stderr)
        result = 3
    raise SystemExit(result)
