"""Build and test the two implementations of the frozen machine session.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/session_delivery.py build NEW_DIRECTORY
    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/session_delivery.py native DIRECTORY ARCH DRIVER SHA256

Build the Lean imports and the driver first (results-session-client.md).
SHA256 is the expected digest of the test executable DRIVER/trial. Run
only locally built test images, on the matching processor.
"""
from collections import Counter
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

from contract_evidence import (CORE, HERE, audit, compile_object, ode_canon, read,
                               require_assertions, save, statement)
from delivery import audited, install, put, recipient
from session_native import STRIDE

ARCHES = ('x86_64', 'arm64')
STARTS, FEEDS, QUERIES = ('clear', 'set'), ('feed', 'feed2'), ('get', 'invert')
ROLES = STARTS + FEEDS + QUERIES
# Reproduce exactly the first twelve pairs. This checks the experiment's
# inputs; neither the promise nor the substitution theorem pins a program.
PAIRS = '35fafa2dbdc3c59aaad36ab150600db7e1b4ae1460b6d5988b43afa5c40b70cc'


def frozen():
    text = read(HERE/'results-session-client.md').decode()
    ids = re.findall(r'`([a-z2-7]{52})`', text)
    assert len(set(ids)) == len(ids) == 5
    pins = re.findall(r'`([a-f0-9]{64})`', text)
    client = [HERE/'SessionClient.lean', CORE/'.lake/build/lib/lean/SessionClient.olean',
              HERE/'session_native.py']
    assert [sha256(read(p)).hexdigest() for p in client] == pins[:3]
    wanted = dict(zip(STARTS + ('feed',) + QUERIES, ids))
    wanted['feed2'] = wanted['feed']
    return wanted, pins[3]


def source(role, wrong=False):
    if role in STARTS:
        args = 'out: &out [u8; 1]'
        value = '0' if role == 'clear' else '255'
    elif role in FEEDS:
        args = 'out: &out [u8; 1], s: &[u8; 1], b: u8'
        value = 's[0] ^ b'
    else:
        args = 's: &[u8; 1]'
        value = 's[0]' if role == 'get' else 's[0] ^ 255'
    query = role in QUERIES
    ret = ' -> u64' if query else ''
    clause = 'result == '+value if query else f'out == [{value}]'
    if wrong:
        value = {'clear': '255', 'feed': 's[0]', 'get': 's[0] ^ 255'}[role]
    if role == 'feed2':
        value = 'b ^ s[0]'
    body = ('return ' if query else 'out[0] := ') + value
    return f'extern "C" fn example({args}){ret}\n    ensures {clause}\n    stack(0)\n{{\n    {body}\n}}\n'


def supply(d, key, arch, cid):
    d.mkdir(parents=True)
    save(d/'x.ode', source(key))
    r = audit.pack_verified(str(d/'x.ode'), str(d/'x.o'), str(d/'x.proof'), fn_name='example',
                            target=arch, c_abi=True, verifier='both')
    assert r['verdict'] == 'shown' and r['contract_b32'] == cid, r['errors']


def controls(work, d, key, arch, ids):
    # An ordinary isolated CLI receives the original pairs, then deliberate
    # changes. No machine proof is generated for the wrong instructions.
    obj, proof = read(d/'x.o'), read(d/'x.proof')
    cid = ids[key]
    yield recipient(work, arch, obj, proof, cid)
    yield recipient(work, arch, obj, None, cid)
    yield recipient(work, arch, obj, b'', cid, ('ode_'+cid, 'no proof section', 'no proof section'))
    other = ids['set' if key == 'clear' else 'clear']
    yield recipient(work, arch, obj, proof, other, 'contract hash mismatch')
    if key in ('clear', 'feed', 'get'):
        with TemporaryDirectory() as tmp:
            src = Path(tmp)/'wrong.ode'
            save(src, source(key, wrong=True))
            wrong = read(compile_object(src, arch, cid, 'example'))
            assert wrong != obj
        yield recipient(work, arch, wrong, proof, cid, ('ode_'+cid, 'need entail', 'proof ended early'))


def decode(d, arch, cid):
    obj, proof = d/'x.o', d/'x.proof'
    r = audited(obj, proof, arch, cid, 1)
    symbol = 'ode_'+cid
    assert read(proof) == f'for {symbol}\n'.encode()
    assert r['binary_b32'] == ode_canon.blake3_b32(read(obj))
    elf = audit.parse_elf64(read(obj))
    section, = elf['by_name']['.text']
    code = section['body']
    _, fn = elf['symbols']
    assert (fn['name'], fn['shndx'], fn['value'], fn['size']) == (symbol, section['idx'], 0, len(code))
    assert [s for s in elf['sections'] if s['flags'] & audit.SHF_ALLOC] == [section]
    assert not any(s['type'] in (audit.SHT_REL, audit.SHT_RELA) for s in elf['sections'])
    c = r['coverage']
    assert 0 < len(code) == c['text_bytes'] == c['code_bytes'] <= STRIDE
    lines = statement.statement(ode_canon.bind_symbol(r['canonical_ocl'], symbol), [(str(obj), symbol)])
    pc = 0
    instructions = [line.split() for line in lines if line.startswith('i ')]
    for _, start, end, *op in instructions:
        assert pc == int(start) < int(end) and op
        pc = int(end)
    assert pc == len(code) and len(instructions) == c['instructions']
    save(d/'x.statement', '\n'.join(lines)+'\n')
    return code, len(instructions)


def selections():
    for roles in product(STARTS, FEEDS, QUERIES):
        a, _, q = roles
        yield roles, (a, q) in (('clear', 'get'), ('set', 'invert'))


def replay(snapshot, expected):
    # WordMeaning already has a main. Elaborate the theorem and use the IO
    # entry point to fold the files with Reader. Only the temporary path
    # goes into this invocation. The jobs themselves are data, never Lean.
    src = read(HERE/'SessionDelivery.lean').decode()
    path = json.dumps(str(snapshot), ensure_ascii=False)
    proc = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=CORE, text=True,
                          input=src+f'\n#eval Session.replay {path}\n', stdout=subprocess.PIPE)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        proc.check_returncode()
    names = re.findall(r'^#print axioms (Session\.\S+)$', src, re.M)
    assert names[-1] == 'Session.classify' and len(set(names)) == len(names) == 19
    axioms = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names]
    axioms[0] = "'Session.law' depends on axioms: [propext, Quot.sound]"
    assert proc.stdout.splitlines() == axioms + expected, proc.stdout
    return proc.stdout


def receive(out, snapshot, ids):
    # Only pairs move to the new directory. Derive both the statements for
    # Lean and the bytes for the hardware test from these very same files.
    sums, codes, expected = {}, {}, []
    for arch in ARCHES:
        for role in ROLES:
            d = snapshot/role/arch
            d.mkdir(parents=True)
            for suffix in ('o', 'proof'):
                rel = f'{role}/{arch}/x.{suffix}'
                b = read(out/rel)
                put(snapshot/rel, b)
                sums[rel] = sha256(b).hexdigest()
            code, n = decode(d, arch, ids[role])
            codes[arch, role] = code
            expected.append(f'leaf {arch}/{role} ode_{ids[role]} {n}')
        assert codes[arch, 'feed'] != codes[arch, 'feed2']
        for roles, match in selections():
            label = '/'.join((arch, *roles))
            result = 'shown; second writer: 255' if match else 'refused with a proof; first query: 255'
            expected.append(f'{label} {result}')
    log = replay(snapshot, expected)
    pin = sha256(json.dumps(sums, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    assert pin == PAIRS, pin
    return codes, log


def build(out):
    ids, _ = frozen()
    out.mkdir(parents=True)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        install(work)
        for arch in ARCHES:
            counts = Counter()
            for role in ROLES:
                d = out/role/arch
                supply(d, role, arch, ids[role])
                counts.update(controls(work, d, role, arch, ids))
            assert counts == dict(shown=6, usage=6, binding=6, proof=9), counts
            print('individual audits', arch, dict(counts))
    with TemporaryDirectory() as tmp:
        snapshot = Path(tmp)
        _, log = receive(out, snapshot, ids)
        for role, arch in product(ROLES, ARCHES):
            rel = f'{role}/{arch}/x.statement'
            put(out/rel, read(snapshot/rel))
        save(out/'session.log', log)
        print(log, end='')


def image(arch, codes, roles, stride):
    nop = bytes.fromhex('1f2003d5') if arch == 'arm64' else b'\x90'
    result = bytearray()
    for i, role in enumerate(roles):
        gap = stride*i - len(result)
        code = codes[arch, role]
        assert 0 < len(code) <= stride and stride % len(nop) == len(code) % len(nop) == 0
        result.extend(nop * (gap // len(nop)))
        result.extend(code)
    return bytes(result)


def native(out, arch, driver, expected):
    assert (platform.system(), platform.machine()) == {
        'x86_64': ('Linux', 'x86_64'), 'arm64': ('Darwin', 'arm64')}[arch]
    ids, c_pin = frozen()
    assert sha256(read(driver/'client.c')).hexdigest() == c_pin
    binary = read(driver/'trial')
    assert sha256(binary).hexdigest() == expected
    with TemporaryDirectory() as tmp:
        snapshot = Path(tmp)
        codes, _ = receive(out, snapshot, ids)
        program = snapshot/'trial'
        put(program, binary)
        program.chmod(0o700)
        for roles, match in selections():
            if not match:
                continue
            path = snapshot/'-'.join(roles)
            put(path, image(arch, codes, roles, STRIDE))
            block = read(path)
            for offset, role in zip((0, 256, 512), roles, strict=True):
                code = codes[arch, role]
                assert block[offset:offset+len(code)] == code
            assert len(block) == 512+len(codes[arch, roles[-1]])
            output = subprocess.check_output([str(program), str(path)], text=True)
            assert output == 'sessions 66049 feeds 133632 queries 166658\n', output
            print(arch, path.name, sha256(block).hexdigest(), output.strip())


if __name__ == '__main__':
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    if len(sys.argv) == 3 and sys.argv[1] == 'build':
        build(Path(sys.argv[2]).resolve())
    elif len(sys.argv) == 6 and sys.argv[1] == 'native' and sys.argv[3] in ARCHES:
        native(Path(sys.argv[2]).resolve(), sys.argv[3], Path(sys.argv[4]).resolve(), sys.argv[5])
    else:
        raise SystemExit('use: session_delivery.py build OUT | native OUT {x86_64,arm64} DRIVER SHA256')
