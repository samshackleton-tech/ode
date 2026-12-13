"""Bind the five-entry worlds and run the frozen relay driver.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/relay_delivery.py PAIRS OUT ARCH DRIVER SHA256

Read only the proof-carrying x.o from each role of the session experiment.
Use the checked-out Lean proofs, locally built driver and independent
expectations. No production step takes place in this script.
"""
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from contract_evidence import CORE, HERE, read, require_assertions, save
from delivery import put
from relay_native import SLOT
from session_delivery import ARCHES, FEEDS, frozen, image, receive

BASES = (4096, 4224, 4352, 4480, 4608)
EXPECTED = ('starts 397830 feeds 532996 queries 668168 from 134658 131586 '
            'moves 384 132738 132994 128\n')


def check_driver(driver, digest):
    pins = re.findall(r'`([a-f0-9]{64})`', read(HERE/'results-relay-client.md').decode())
    declared = [HERE/'RelayClient.lean', CORE/'.lake/build/lib/lean/RelayClient.olean',
                HERE/'relay_native.py', driver/'client.c']
    assert [sha256(read(p)).hexdigest() for p in declared] == pins[:4]
    binary = read(driver/'trial')
    assert sha256(binary).hexdigest() == digest
    return binary


def events(snapshot, arch, roles, src, dst, side):
    # Predict every fetch from the decoded offsets. State the data
    # accesses independently of the execution model used in Lean.
    for slot in (3+src, dst, 2):
        lines = read(snapshot/roles[slot]/arch/'x.statement').splitlines()
        pcs = [int(line.split()[1]) for line in lines if line.startswith(b'i ')]
        for index, pc in enumerate(pcs):
            yield f'{BASES[slot]+pc}:0'
            if index == 0 and slot >= 3:
                yield f'{1024+side}:1'
            if index == 0 and slot == 2:
                yield '1024:1'
            if index == len(pcs)-2 and slot <= 2:
                yield '1025:1' if slot == 2 else '1024:1'
            if index == len(pcs)-1 and arch == 'x86_64':
                yield '2040:8'


def replay(pairs, snapshot, ids):
    # receive verifies the original twelve libraries on both engines. It
    # reconstructs the statements and checks the original three-entry
    # results. The latter are not premises of the five-entry proof.
    codes, _ = receive(pairs, snapshot, ids)
    src = read(HERE/'RelayDelivery.lean').decode()
    path = json.dumps(str(snapshot), ensure_ascii=False)
    p = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=CORE, text=True,
                       input=src+f'\n#eval Session.fiveReplay {path}\n', stdout=subprocess.PIPE)
    if p.returncode:
        print(p.stdout, file=sys.stderr)
        p.check_returncode()
    names = re.findall(r'^#print axioms (Session\.\S+)$', src, re.M)
    assert names[-1] == 'Session.deliver' and len(set(names)) == len(names) == 9
    expected = [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
    worlds = {}
    for arch in ARCHES:
        for role in ('clear', 'set', 'get', 'invert', *FEEDS):
            n = read(snapshot/role/arch/'x.statement').count(b'\ni ')
            expected.append(f'leaf {arch}/{role} ode_{ids[role]} {n}')
            if role not in FEEDS:
                continue
            for order, roles in [('AB', ('clear', 'set', role, 'get', 'invert')),
                                 ('BA', ('set', 'clear', role, 'invert', 'get'))]:
                label = f'{arch}/{role}/{order}'
                worlds[label] = (arch, roles)
                places = [f'{pc}:ode_{ids[r]}' for pc, r in zip(BASES, roles, strict=True)]
                expected.append(' '.join(['shown', label, *places]))
                for i, j, side in product((False, True), repeat=3):
                    indices = [str(x).lower() for x in (i, j, side)]
                    trace = events(snapshot, arch, roles, i, j, side)
                    expected.append(' '.join(['trace', label, *indices, *trace]))
    assert p.stdout.splitlines() == expected, p.stdout
    return codes, worlds, p.stdout


def matches(block, arch, roles, codes):
    # Compare the actual image with the picked functions and all gaps,
    # independently of the loop that placed them. No trailing padding.
    if len(block) != 512 + len(codes[arch, roles[-1]]):
        return False
    nop = bytes.fromhex('1f2003d5') if arch == 'arm64' else b'\x90'
    for pc, role in zip(BASES, roles, strict=True):
        code = codes[arch, role]
        at = pc-4096
        if not 0 < len(code) <= 128 or block[at:at+len(code)] != code:
            return False
        if pc != BASES[-1]:
            pad = block[at+len(code):at+128]
            if pad != nop * (len(pad)//len(nop)):
                return False
    return True


def controls(block, arch, roles, codes):
    for i in (0, 128, 256, 384, 512, 127):
        bad = bytearray(block)
        bad[i] ^= 1
        assert not matches(bad, arch, roles, codes)
    assert not matches(block+b'\0', arch, roles, codes)
    a, b, u, f, g = roles
    assert not matches(block, arch, (a, b, u, g, f), codes)
    # The other feed is correct too, but it is not this selection.
    other, = (key for key in FEEDS if key != u)
    assert not matches(block, arch, (a, b, other, f, g), codes)


def run(pairs, out, host, driver, digest):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    assert (platform.system(), platform.machine()) == {
        'x86_64': ('Linux', 'x86_64'), 'arm64': ('Darwin', 'arm64')}[host]
    out.mkdir(parents=True)
    binary = check_driver(driver, digest)
    ids, _ = frozen()
    with TemporaryDirectory() as tmp:
        snap = Path(tmp)
        codes, worlds, log = replay(pairs, snap, ids)
        save(out/'binding.log', log)
        print(log, end='')
        receipts = []
        tests = []
        for label, (arch, roles) in worlds.items():
            block = image(arch, codes, roles, SLOT)
            assert matches(block, arch, roles, codes)
            controls(block, arch, roles, codes)
            receipts.append(f'{label} {len(block)} {sha256(block).hexdigest()}')
            if arch == host:
                path = snap/label.replace('/', '-')
                put(path, block)
                tests.append((path, block))
        assert len(set(receipts)) == 8 and len(tests) == 4
        save(out/'images.log', '\n'.join(receipts)+'\n')
        program = snap/'trial'
        put(program, binary)
        program.chmod(0o700)
        observations = []
        for path, block in tests:
            assert read(path) == block
            answer = subprocess.check_output([str(program), str(path)], text=True)
            assert answer == EXPECTED, answer
            print(path.name, answer, end='')
            observations.append(path.name+' '+answer)
        save(out/'native.log', ''.join(observations))


if __name__ == '__main__':
    if len(sys.argv) != 6 or sys.argv[3] not in ARCHES:
        raise SystemExit('usage: relay_delivery.py PAIRS OUT {x86_64,arm64} DRIVER SHA256')
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), sys.argv[3],
        Path(sys.argv[4]).resolve(), sys.argv[5])
