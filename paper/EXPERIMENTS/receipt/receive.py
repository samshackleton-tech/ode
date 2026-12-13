"""Ask whether one received library satisfies the whole byte agreement.

    ODE_PROOF_CACHE=0 python3 -IB receive.py ARCH CONTRACT_ID LIBRARY.o

This experiment fixes the caller and layout, but not the three supplied
routines, their mathematical bodies or their proofs. No library runs.
"""
from hashlib import sha256
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(ROOT/'lang'))
import ode_audit as audit
import ode_canon
import statement
from session_order import LOCAL, PARAMETERS

# The code column in the caller freeze. These are not supplier digests.
CLIENT = {
    'x86_64': 'c8a9fc4b24823aa029e0b1cbbb583d02d9e8af94396527f05a353f88db1fdd45',
    'arm64': '7ce863c4dd0517771ce4b8e60a2a087b03a3c238d7424c3b7f785f41db68b672',
}
LOCAL_NAMES = ['start', 'feed', 'readout', 'client']


def require(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def layout(elf, arch, export):
    """Check the envelope and all five fixups. Return the three sizes."""
    arm = arch == 'arm64'
    sections = elf['sections']
    require([s['name'] for s in sections] == [
        '', '.text', '.note.GNU-stack', '.rela.text', '.symtab', '.strtab',
        '.shstrtab', '.ode.ocl', '.ode.proof'], 'different section layout')
    text, rela, symtab = (sections[i] for i in (1,3,4))
    require([s['type'] for s in sections] == [0,1,1,4,2,3,3,1,1] and
            [s['flags'] for s in sections] == [0,6,0,64,0,0,0,0,0] and
            elf['shstrndx'] == 6 and text['align'] == 16 and sections[2]['size'] == 0 and
            (rela['info'], rela['link'], rela['entsize']) == (1,4,24) and
            (symtab['info'], symtab['link'], symtab['entsize']) == (5,5,24),
            'different section attributes')
    entry = bytes.fromhex('00000014' if arm else 'e900000000')
    code = text['body']
    table = elf['symbols']
    require(len(table) == 6 and len(code) == (116 if arm else 120), 'different extent')
    sizes = [s['size'] for s in table[1:4]]
    expected = [('',0,0,0,0,0,0)]
    for i, (name, size) in enumerate(zip(LOCAL_NAMES, [*sizes,len(code)-64], strict=True), 1):
        expected.append((name,0,2,0,1,16*i,size))
    expected.append((export,1,2,0,1,0,len(entry)))
    fields = ('name','bind','type','other','shndx','value','size')
    require([tuple(s[k] for k in fields) for s in table] == expected, 'different symbols')
    require(code.startswith(entry), 'different jump')
    require(sha256(code[64:]).hexdigest() == CLIENT[arch], 'different caller bytes')
    pad = bytes.fromhex('1f2003d5' if arm else '90')
    for i, size in enumerate([len(entry),*sizes]):
        require(0 < size <= 16 and size % len(pad) == 0 and
                code[16*i+size:16*i+16] == pad*((16-size)//len(pad)), 'different slot or padding')
    refs = [(pos, ref >> 32, ref & 0xffffffff, addend)
            for pos, ref, addend in struct.iter_unpack('<QQq', rela['body'])]
    calls = (16,24,32,36) if arm else (14,26,39,47)
    want = [(0,4,282,0) if arm else (1,4,4,-4)]
    for pc, index in zip(calls, (1,2,2,3), strict=True):
        want.append((64+pc,index,283,0) if arm else (64+pc,index,4,-4))
    require(refs == want, 'different relocations')
    return sizes


def declarations(local):
    # The normal statement omits the types of definition parameters.
    # Check the agreed signatures here, without comparing the bodies.
    items = ode_canon.parse_ode2(local).items
    require(len(items) == 7 and local.endswith('\n'+LOCAL), 'different local contracts')
    for fn, (name, params) in zip(items[:3], PARAMETERS, strict=True):
        require(isinstance(fn, ode_canon.SpecFnDecl) and fn.name == name and
                not fn.idx_params and not fn.requires and fn.decreases is None and
                tuple(p.name for p in fn.params) == params and
                all(not p.comptime and p.storage is None and ode_canon.format_type(p.ty) == 'nat'
                    for p in fn.params) and ode_canon.format_type(fn.ret_ty) == 'nat',
                'different signature for '+name)


def receive(arch, cid, data):
    require(os.environ.get('ODE_PROOF_CACHE') == '0', 'set ODE_PROOF_CACHE=0')
    require(arch in CLIENT, 'expected x86_64 or arm64')
    with TemporaryDirectory() as directory:
        work = Path(directory)
        snapshot = work/'library.o'
        with snapshot.open('xb') as f:
            f.write(data)
        r = audit.audit_binary(str(snapshot), expect_contract=cid, verifier='both')
        require(r['verdict'] == 'shown', 'application audit: '+'; '.join(r['errors']))
        export = ode_canon.ode_symbol(cid)
        engines = r['verifiers']
        require(set(engines) == {'odeverify','verify2'} and
                all(x['ok'] and x['returncode'] == 0 for x in engines.values()), 'audit incomplete')
        require(r['binary_b32'] == ode_canon.blake3_b32(data) and
                r['symbol'] == export and r['contract_b32'] == cid, 'different application')
        target, abi = ('arm64','AAPCS64') if arch == 'arm64' else ('x86-64','SysV AMD64')
        require(r['target'] == target and r['abi'].startswith(abi), 'different target or ABI')
        elf = audit.parse_elf64(data)
        sizes = layout(elf, arch, export)
        evidence = audit.embedded_proof(elf)
        order, local, raw = audit.split_proof_bundle(evidence)
        require(len(evidence) == r['proof_bytes'] and order == [*LOCAL_NAMES,export],
                'different verification order')
        declarations(local)
        require(raw.count(b'\nfor client\nfor ') == 1, 'different caller records')

        # A private reader job, from the same snapshot as the dual audit.
        bound = ode_canon.bind_symbol(r['canonical_ocl'], export)+'\n'+local
        rows = statement.statement(bound, [(str(snapshot), name) for name in order])
        require([s[3:] for s in rows if s.startswith('fn ')] == order, 'different call order')
        count = sum(s.startswith('i ') for s in rows)
        cover = r['coverage']
        require(cover['functions'] == 5 and cover['local_helpers'] == 4 and
                cover['instructions'] == count and cover['code_bytes'] == cover['text_bytes'],
                'different coverage')
        statement.write_records(work/'job.statement', rows)
        with (work/'job.records').open('xb') as f:
            f.write(raw)
        print('application: shown', arch, cid, r['binary_b32'], count, 'instructions')
        engine = HERE/'.lake/build/bin/session-law'
        p = subprocess.run([engine, ROOT, arch, *map(str,sizes)], cwd=work,
                           text=True, capture_output=True)
        require(not p.stderr and p.returncode in (0,1,2) and p.stdout.startswith('session law: '),
                p.stderr.strip() or 'extra evaluation stopped')
        print(p.stdout, end='')
        return p.returncode


if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit('usage: receive.py ARCH CONTRACT_ID LIBRARY.o')
    try:
        with open(sys.argv[3], 'rb') as f:
            library = f.read()
        outcome = receive(sys.argv[1], sys.argv[2], library)
    except (ValueError, OSError, SystemExit) as error:
        print('stopped:', error, file=sys.stderr)
        outcome = 3
    raise SystemExit(outcome)
