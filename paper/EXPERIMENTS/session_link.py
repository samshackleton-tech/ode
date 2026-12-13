"""Compare questions about one library, changing one choice at a time.

The assembler and the auditor get their inputs in separate directories.
The surrounding experiment also checks exact byte and record identities
and applies the Lean theorems to the decoded jobs. Keep only the four
complete choices after all checks pass. No native execution here.
"""
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

import contract_first as first
from contract_evidence import (HERE, audit, lean_replay, ode_canon, read, require_assertions,
                               statement)
from delivery import AUDIT_FILES, TARGET, install, put, recipient
from elf_fixture import changed
from session_caller import frozen
from session_order import CID, SYMBOL, commission
from session_supply import OPS, TARGETS, inputs

VARIANTS = ('direct', 'flip')
ROLES = (*OPS, 'client', SYMBOL)
OFFER_PIN = '725d532ed08862c3727cf31ab5634d492b7ea066f899487f78e65d85df77ed4d'


def offers(folder):
    files = {p.relative_to(folder).as_posix(): sha256(read(p)).hexdigest()
             for p in folder.rglob('*') if p.is_file()}
    digest = sha256(json.dumps(files, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    assert len(files) == 16 and digest == OFFER_PIN, digest
    return files


def match_offers(folder):
    with TemporaryDirectory() as td:
        root = Path(td)
        for v, arch in product(VARIANTS, TARGETS):
            stage = root/v/arch
            stage.mkdir(parents=True)
            inputs(folder/v/arch, arch, stage)
        replay('SessionOffer', root)


def replay(module, directory):
    r = lean_replay(module, directory)
    if r.returncode or r.stderr:
        raise RuntimeError(r.stdout+r.stderr)
    print(r.stdout, end='')


def inventory(folder, extras=()):
    found = {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}
    assert found == set(AUDIT_FILES).union(extras), found


def assemble(folder, arch, units):
    script = 'compose_session.py'
    extras = [script]
    for n, blob in units.items():
        name = ('entry' if n == SYMBOL else n)+'.o'
        put(folder/name, blob)
        extras.append(name)
    inventory(folder, extras)
    p = subprocess.run([sys.executable, '-IB', script, TARGET[arch][0], CID],
                       cwd=folder, capture_output=True)
    assert p.returncode == 0 and not p.stderr, p.stderr
    inventory(folder, extras)
    for name in extras[1:]:
        (folder/name).unlink()
    return p.stdout


def symbols(elf):
    return [(s['name'], s['bind'], s['type'], s['shndx'], s['value'], s['size'])
            for s in elf['symbols']]


def ledger(arch, units, data):
    """Account for the original instructions, symbols, padding and relocations."""
    arm = arch == 'arm64'
    nop = bytes.fromhex('1f2003d5') if arm else b'\x90'
    parts = {n: audit.parse_elf64(b) for n, b in units.items()}
    merged = audit.parse_elf64(data)
    blank = ('', 0, 0, 0, 0, 0)
    names = [blank]
    sizes = {}
    relocated = []
    image = bytearray()
    entry = SYMBOL
    for n, offset in zip((entry, *OPS, 'client'), (0, 16, 32, 48, 64), strict=True):
        part = parts[n]
        assert part['target'] == merged['target'] == TARGET[arch][0]
        code, = part['by_name']['.text']
        assert 0 <= offset-len(image) < 16 and (offset-len(image)) % len(nop) == 0
        image.extend(nop*((offset-len(image))//len(nop)))
        image.extend(code['body'])
        sizes[n] = code['size']
        external = ['client'] if n == entry else list(OPS) if n == 'client' else []
        assert symbols(part) == [blank, (n,1,2,1,0,sizes[n])] + [(x,1,0,0,0,0) for x in external]
        if n != entry:
            names.append((n,0,2,1,offset,sizes[n]))
        if n == entry:
            refs = [(0,282,0,'client')] if arm else [(1,4,-4,'client')]
        elif n == 'client':
            refs = first.relocations(part)
            assert [row[-1] for row in refs] == ['start', 'feed', 'feed', 'readout']
        else:
            refs = []
        if refs:
            assert first.relocations(part) == refs
            relocated.extend((pc+offset, kind, extra, target) for pc, kind, extra, target in refs)
        else:
            assert '.rela.text' not in part['by_name']
    names.append((entry,1,2,1,0,sizes[entry]))
    assert symbols(merged) == names and merged['by_name']['.symtab'][0]['info'] == 5
    text, = merged['by_name']['.text']
    assert text['idx'] == 1 and text['body'] == image and first.relocations(merged) == relocated
    ocl, = merged['by_name']['.ode.ocl']
    assert ocl['body'] == commission().encode() == parts[entry]['by_name']['.ode.ocl'][0]['body']

    # The two blocks of declarations and all five sets of records are
    # literal input bytes. Only the envelope and its order line are new.
    certificate = audit.embedded_proof(merged)
    order, helper, raw = audit.split_proof_bundle(certificate)
    by_name = {n: audit.split_proof_bundle(audit.embedded_proof(elf)) for n, elf in parts.items()}
    assert order == list(ROLES)
    assert helper == by_name[entry][1]+'\n'+by_name['client'][1]
    assert raw == b''.join(by_name[n][2] for n in ROLES)
    return sizes


def controls(work, arch, data):
    other = commission().replace('stack(32)', 'stack(48)')
    assert ode_canon.is_canonical(other)
    wrong = ode_canon.blake3_b32(other.encode())
    assert recipient(work, arch, data, wrong, 'contract hash mismatch') == 'binding'

    elf = audit.parse_elf64(data)
    proof = audit.embedded_proof(elf)
    assert proof.endswith(b't carry 0\n')
    broken = changed(data, body=proof[:-2]+b'1\n')
    failure = (SYMBOL, 'the value held is of another use', 'mismatched call')
    assert recipient(work, arch, broken, CID, failure) == 'proof'

    # The third relocation is the first feed. Redirect it to readout.
    before = first.relocations(elf)
    assert before[2][3] == 'feed' and elf['symbols'][3]['name'] == 'readout'
    rela, = elf['by_name']['.rela.text']
    moved = bytearray(data)
    struct.pack_into('<I', moved, rela['offset']+2*24+12, 3)
    after = first.relocations(audit.parse_elf64(moved))
    assert after == before[:2]+[(*before[2][:3], 'readout')]+before[3:]
    for variant in (broken, moved):
        assert sum(x != y for x, y in zip(data, variant, strict=True)) == 1
    failure = ('client', 'need held', 'proof ended early')
    assert recipient(work, arch, bytes(moved), CID, failure) == 'proof'
    inventory(work)


def stage_job(folder, label, obj):
    # A temporary pair for the additional mathematical claims, never an
    # input to object audit. Both pieces of evidence came from the object.
    path = folder/(label+'.o')
    put(path, obj)
    _, helper, raw = audit.split_proof_bundle(audit.read_proof(path))
    bound = ode_canon.bind_symbol(commission(), SYMBOL)+'\n'+helper
    lines = statement.statement(bound, [(str(path), n) for n in ROLES])
    assert [s[3:] for s in lines if s.startswith('fn ')] == list(ROLES)
    statement.write_records(folder/(label+'.statement'), lines)
    put(folder/(label+'.proof'), raw)
    return sum(s.startswith('i ') for s in lines)


def trials(arch, caller, suppliers, pins, jobs, assembly, audit_only):
    client = frozen(caller/arch/'client.o', arch)
    jobs.mkdir()
    for choices in product((0,1), repeat=4):
        i, j, k, m = choices
        label = ''.join(map(str, choices))
        units = {'client': client}
        for n, bit in zip((*OPS,SYMBOL), choices, strict=True):
            rel = VARIANTS[bit]+'/'+arch+'/'+('entry' if n == SYMBOL else n)+'.o'
            units[n] = read(suppliers/rel)
            assert sha256(units[n]).hexdigest() == pins[rel]
        data = assemble(assembly, arch, units)
        sizes = ledger(arch, units, data)
        expect = None
        if not i == k == m:
            expect = ('start' if i != m else 'readout', 'need spec', 'proof ended early')
        outcome = recipient(audit_only, arch, data, CID, expect)
        inventory(audit_only)
        assert outcome == ('shown' if expect is None else 'proof')
        instructions = stage_job(jobs, label, data)
        print(arch, label, outcome, len(data), instructions, sum(sizes.values()),
              len(audit.embedded_proof(audit.parse_elf64(data))), ode_canon.blake3_b32(data))
        if i == j == k == m:
            controls(audit_only, arch, data)
            assert recipient(audit_only, arch, data, CID) == 'shown'
            inventory(audit_only)
    assert frozen(caller/arch/'client.o', arch) == client


def run(caller, suppliers, out):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    pins = offers(suppliers)
    match_offers(suppliers)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        assembly, audit_only = root/'assembly', root/'audit'
        install(assembly)
        install(audit_only)
        shutil.copy2(HERE/'compose_session.py', assembly/'compose_session.py')
        for arch in TARGETS:
            trials(arch, caller, suppliers, pins, root/arch, assembly, audit_only)
        replay('SessionImage', root)
        assert offers(suppliers) == pins
        out.mkdir()
        for arch in TARGETS:
            (out/arch).mkdir()
            for label, name in zip(('0000','1111'), VARIANTS, strict=True):
                put(out/arch/(name+'.o'), read(root/arch/(label+'.o')))


if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit('usage: session_link.py CALLERS OFFERS NEW_DIRECTORY')
    run(*(Path(arg).resolve() for arg in sys.argv[1:]))
