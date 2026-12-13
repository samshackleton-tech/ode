"""Try the controlled pair against the recipient fixed before either offer.

    ODE_PROOF_CACHE=0 python3 two_bits.py FROZEN_CALLERS NEW_DIRECTORY

The test driver has the sources. The assembler and both receipt processes
have only their respective tools and objects. Neither library runs.
"""
from hashlib import sha256
from itertools import product
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from contract_evidence import HERE, ROOT, audit, ode_canon, read, require_assertions
from delivery import install, put, recipient
from session_caller import frozen
from session_link import ROLES, assemble, inventory, ledger
from session_order import CID, SYMBOL
from session_supply import TARGETS, build

OFFERS = ('mask', 'drift')
READER = 'paper/EXPERIMENTS/receipt/receive.py'
EXTRA = (READER, 'paper/EXPERIMENTS/receipt/.lake/build/bin/session-law',
         'paper/EXPERIMENTS/session_order.py')


def bits(a, b):
    """Every differing bit in the whole file, with the low bit first."""
    return [(i, j) for i, (left, right) in enumerate(zip(a, b, strict=True))
            if left != right for j in range(8) if (left ^ right) & (1 << j)]


def compare(arch, objects):
    a, b = objects[0,0], objects[1,1]
    code, math = bits(a, b)
    elf = audit.parse_elf64(a)
    text, = elf['by_name']['.text']
    section, = elf['by_name']['.ode.proof']
    feed, = (s for s in elf['symbols'] if s['name'] == 'feed')
    assert text['offset'] + text['size'] <= section['offset']
    assert 0 <= code[0]-text['offset']-feed['value'] < feed['size']
    assert section['offset'] <= math[0] < section['offset']+section['size']
    assert a[math[0]] == ord('0') and b[math[0]] == ord('1')
    assert a[:math[0]].endswith(b'    s ^ b ^ ')
    for i in (0, 1):
        start = objects[i,i]
        assert bits(start, objects[1-i,i]) == [code]
        assert bits(start, objects[i,1-i]) == [math]
    print(arch, len(a), 'bytes; code bit', code, 'definition bit', math)


def receive_one(reader, arch, data, code, math):
    put(reader/'in.o', data)
    inventory(reader, (*EXTRA, 'in.o'))
    r = subprocess.run([sys.executable, '-IB', READER, arch, CID, 'in.o'],
                       cwd=reader, text=True, capture_output=True)
    assert read(reader/'in.o') == data
    (reader/'in.o').unlink()
    inventory(reader, EXTRA)
    if code != math:
        assert r.returncode == 3 and not r.stdout, r
        assert 'odeverify refused' in r.stderr and 'in feed;' in r.stderr
        assert 'verify2 refused' in r.stderr and 'in `feed`' in r.stderr
        print('both stopped at feed')
        return
    expected = ('shown (answer 0)', 'refused with a proof (answer 1)')[math]
    assert r.returncode == math and not r.stderr, r
    application, law = r.stdout.splitlines()
    digest = ode_canon.blake3_b32(data)
    assert application.startswith(f'application: shown {arch} {CID} {digest} ')
    assert law == 'session law: '+expected, law
    print(application)
    print(law)


def trial(arch, client, offers, assembler, ordinary, reader, records):
    objects = {}
    for code, math in product((0, 1), repeat=2):
        units = {'client': client}
        for role in ROLES:
            if role == 'client':
                continue
            name = 'entry' if role == SYMBOL else role
            variant = OFFERS[code if role == 'feed' else math]
            units[role] = read(offers/variant/arch/(name+'.o'))
        data = assemble(assembler, arch, units)
        sizes = ledger(arch, units, data)
        objects[code,math] = data
        proof = audit.embedded_proof(audit.parse_elf64(data))
        records.add(audit.split_proof_bundle(proof)[2])
        print(arch, code, math, 'instruction bytes', sum(sizes.values()), 'section', len(proof))
        failure = None if code == math else ('feed', 'need spec', 'proof ended early')
        status = recipient(ordinary, arch, data, CID, failure)
        assert status == ('shown' if code == math else 'proof')
        inventory(ordinary)
        receive_one(reader, arch, data, code, math)
    compare(arch, objects)
    return objects


def run(callers, out):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    out.mkdir()
    records = set()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        offers = work/'offers'
        build(offers, OFFERS)
        assembler, ordinary, reader = work/'assembler', work/'audit', work/'reader'
        for p in (assembler, ordinary, reader):
            install(p)
        shutil.copy2(HERE/'compose_session.py', assembler/'compose_session.py')
        for name in EXTRA:
            (reader/name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT/name, reader/name)
        for arch in TARGETS:
            path = callers/arch/'client.o'
            client = frozen(path, arch)
            objects = trial(arch, client, offers, assembler, ordinary, reader, records)
            assert frozen(path, arch) == client
            # Both diagonal choices meet the application order. Only Mask
            # meets the session law. Save neither of the crossed cases.
            (out/arch).mkdir()
            for i, variant in enumerate(OFFERS):
                put(out/arch/(variant+'.o'), objects[i,i])
    raw, = records
    print('common proof records', len(raw), sha256(raw).hexdigest())


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: two_bits.py FROZEN_CALLERS NEW_DIRECTORY')
    run(*(Path(arg).resolve() for arg in sys.argv[1:]))
