"""Two independent suppliers per delivery. Use the saved output of bit_client.py.

    export ODE_PROOF_CACHE=0
    python3 paper/EXPERIMENTS/bit_delivery.py build CALLERS NEW_DIRECTORY
    python3 paper/EXPERIMENTS/bit_delivery.py native CALLERS DIRECTORY ARCH

Build the Lean imports through BitClient first. Only positive cases in
the pinned receipt reach the native harness, after both verifiers agree.
"""
from collections import Counter
import os
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

import bit_client as client
from bit_client import ENTRY, IDS, NAMES, PAIRS, roles, wrong
from contract_evidence import audit, lean_replay, ode_canon, read, require_assertions, save, statement
from contract_first import files, relocations
from data_delivery import image
from delivery import TARGET, audited, combine, install, produce, put, recipient, run_scalar
from helper_delivery import predict

# File identity for this trial only. No proof rule depends on these digests.
INPUTS = 'b1bc72328fd75c14945e8364c078422f1d4a2c7fd5b45c243c45313864e68f2d'
ARITH = ENTRY, 'proof of arithmetic does not show', 'arithmetic proof does not refute'
BODIES = {
    's0': 'x << 1',
    's1': 'x + 1',
    's2': '(x << 1) + x',
    's3': '(x << 1) + 1',
    'r0': '((m + 1) >> 1) & 1',
    'r1': '(((m << 1) + m) >> 2) & 1',
    'r2': '(m + 3) >> 2',
    'r3': 'm >> 1',
}


def source(commission, body, arg):
    sig, result, stack, end = commission.splitlines()
    assert sig.startswith('contract (') and sig.endswith(' {') and end == '}'
    header = sig.replace('contract ', 'extern "C" fn leaf')[:-2]+'\n'+result+'\n'+stack
    return header.replace('a0', arg)+'\n{\n    return '+body+'\n}\n'


def pair(path):
    return read(path.with_suffix('.o')), read(path.with_suffix('.proof'))


def store(path, obj, proof):
    path.parent.mkdir(parents=True)
    put(path.with_suffix('.o'), obj)
    put(path.with_suffix('.proof'), proof)


def joined(root, s, r):
    return root/f'{s}{r}'/('control' if wrong(s, r) else 'echo')


def pin(root, copy=None):
    require_assertions()
    paths = []
    for arch in client.FROZEN:
        folder = root/arch
        products = [folder/key/'leaf' for key in BODIES] + [joined(folder, s, r) for s, r in PAIRS]
        for p in products:
            paths.extend([p.with_suffix('.o'), p.with_suffix('.proof')])
            if copy is not None:
                store(copy/p.relative_to(root), *pair(p))
    digest = client.manifest(root, paths)
    assert digest == INPUTS, digest
    if copy is not None:
        pin(copy)


def build(callers, out):
    require_assertions()
    texts = client.contracts()
    out.mkdir(parents=True)
    # No caller files enter any supplier build. Each pack runs separately.
    for key, body in BODIES.items():
        code = source(texts[key], body, 'x' if key.startswith('s') else 'm')
        for arch in client.FROZEN:
            p = out/arch/key/'leaf'
            store(p, *produce(arch, IDS[key], texts[key], 'leaf', code))
            audited(p.with_suffix('.o'), p.with_suffix('.proof'), arch, IDS[key], 1)

    client.pin(callers)
    for arch in client.FROZEN:
        folder = out/arch
        for s, r in PAIRS:
            obj, _, _ = files(callers/arch/f'{s}{r}')
            cert = client.proof_file(callers, arch, s, r)
            parts = [(IDS[k], *pair(folder/k/'leaf')) for k in roles(s, r)[:2]]
            parts.append((IDS['id'], read(obj), read(cert)))
            reason = ARITH if wrong(s, r) else None
            store(joined(folder, s, r), *combine(arch, parts, reason))
    client.pin(callers)
    pin(out)


def leaf(work, path, arch, cid, text, other):
    """Decode a single scalar operation and audit it against the selected ID."""
    obj, proof = pair(path)
    symbol = ode_canon.ode_symbol(cid)
    elf = audit.parse_elf64(obj)
    assert not elf['by_name'].get('.rodata')
    size = len(elf['by_name']['.text'][0]['body'])
    image(elf, text, [(symbol, 1, 2, 1, 0, size)], [])
    assert proof.startswith(('for '+symbol+'\n').encode())
    bound = ode_canon.bind_symbol(text, symbol)
    rows = statement.statement(bound, [(str(path.with_suffix('.o')), symbol)])
    statement.write_records(path.with_suffix('.statement'), rows)
    yield recipient(work, arch, obj, proof, cid)
    yield recipient(work, arch, obj, None, cid)
    yield recipient(work, arch, obj, proof, other, 'contract hash mismatch')
    yield recipient(work, arch, obj, b'', cid, (symbol, 'no proof section', 'no proof section'))


def layout(arch, objects, order, text):
    """Caller, sender, receiver in memory. The latter two become local symbols."""
    a, b, name = order
    arm = arch == 'arm64'
    pad = bytes.fromhex('1f2003d5') if arm else b'\x90'
    offset = 48 if arm else 32
    c, sender, receiver, j = [audit.parse_elf64(blob) for blob in objects]
    for e in (c, sender, receiver, j):
        assert not e['by_name'].get('.rodata') and e['target'] == TARGET[arch][0]
    caller, left, right = [e['by_name']['.text'][0]['body'] for e in (c, sender, receiver)]
    assert len(caller)+len(pad) == offset and 0 < len(left) <= 16
    assert [s['name'] for s in c['symbols'][1:]] == [name, a, b]
    assert relocations(c) == relocations(j)
    symbols = [(a, 0, 2, 1, offset, len(left)), (b, 0, 2, 1, offset+16, len(right)),
               (name, 1, 2, 1, 0, len(caller))]
    rels = ([(8, 283, 1, 0), (20, 283, 2, 0)] if arm else [(5, 4, 1, -4), (16, 4, 2, -4)])
    after = image(j, text, symbols, rels)
    assert after == caller+pad+left+pad*((16-len(left))//len(pad))+right
    for pos, _, i, addend in rels:
        target = j['symbols'][i]['value']
        delta = target + addend - pos
        if arm:
            assert after[pos:pos+4] == bytes.fromhex('00000094')
            assert delta % 4 == 0 and -(2**25) <= delta//4 < 2**25
            assert pos + 4*(delta//4) == target
        else:
            assert after[pos-1:pos+4] == b'\xe8'+bytes(4)
            assert -(2**31) <= delta < 2**31 and pos+4+delta == target
    return {name: 0, a: offset, b: offset+16}


def decode(arch, folder, callers, path, s, r, texts):
    """Reconstruct every input to the Lean replay from the actual pairs."""
    keys = roles(s, r)
    order = [NAMES[k] for k in keys]
    obj, proof = pair(path)
    caller, st, _ = files(callers/arch/f'{s}{r}')
    cert = read(client.proof_file(callers, arch, s, r))
    leaves = [folder/k/'leaf' for k in keys[:2]]
    (left, lp), (right, rp) = map(pair, leaves)
    offsets = layout(arch, (read(caller), left, right, obj), order, texts['id'])
    local = '\n'.join(ode_canon.bind_symbol(texts[k], NAMES[k]) for k in keys[:2])
    names, helper, raw = audit.split_proof_bundle(proof)
    assert names == order and helper == local and raw == lp+rp+cert
    spec = ode_canon.bind_symbol(texts['id'], ENTRY)+'\n'+local
    rows = statement.statement(spec, [(str(path.with_suffix('.o')), n) for n in order])
    old = statement.records(read(st))
    cut = old.index('fn '+ENTRY)
    prefix = [row for p in leaves for row in statement.records(read(p.with_suffix('.statement')))]
    assert [line for line in prefix if not line.startswith('i ')] == old[:cut]
    assert rows == prefix+old[cut:]
    put(path.parent/'raw.proof', raw)
    statement.write_records(path.parent/'echo.statement', rows)
    return offsets, order, spec, rows, (lp, rp, cert)


def events(report, arch, label, rows, offsets, calls, answers):
    for x, y in enumerate(answers):
        if x != y:
            report.append(f'wrong {label} {x} {y}')
    trace = predict(rows, offsets, arch == 'arm64', ENTRY, ([calls[0]], [calls[1]]))
    report.append(f'runs {label} {answers[0]} {answers[1]} {trace}')


def redirect(path, obj, slot, spec, order, rows):
    """Change only the symbol index of one call. Never run this copy natively."""
    rel, = audit.parse_elf64(obj)['by_name']['.rela.text']
    pos = rel['offset'] + 24*slot + 12
    assert struct.unpack_from('<I', obj, pos) == (slot+1,)
    other = obj[:pos] + struct.pack('<I', 2-slot) + obj[pos+4:]
    put(path.with_suffix('.o'), other)
    changed = statement.statement(spec, [(str(path.with_suffix('.o')), n) for n in order])
    (before, after), = [(a, b) for a, b in zip(rows, changed, strict=True) if a != b]
    assert before.startswith('i ') and before.replace(order[slot], order[1-slot]) == after
    statement.write_records(path.with_suffix('.statement'), changed)
    return other, changed


def case(work, snap, arch, s, r, texts, report):
    folder = snap/arch
    path = joined(folder, s, r)
    obj, proof = pair(path)
    offsets, order, spec, rows, sections = decode(arch, folder, snap/'client', path, s, r, texts)
    cid = IDS['id']
    label = f'{arch}/{s}{r}'
    errors = wrong(s, r)
    answers = tuple(x ^ int(x in errors) for x in (0, 1))
    events(report, arch, label, rows, offsets, order, answers)
    if errors:
        yield recipient(work, arch, obj, proof, cid, ARITH)
        report.append('contrary '+label)
        return

    yield recipient(work, arch, obj, proof, cid)
    report.append('closed '+label)
    yield recipient(work, arch, obj, None, cid)
    yield recipient(work, arch, obj, proof, IDS[roles(s, r)[0]], 'contract hash mismatch')
    order_change = proof.replace(order[0].encode(), b'other', 1)
    yield recipient(work, arch, obj, order_change, cid, 'local function set mismatch')
    for name, section in zip(order, sections, strict=True):
        assert proof.count(section) == 1
        yield recipient(work, arch, obj, proof.replace(section, b''), cid,
                        (name, 'no proof section', 'no proof section'))
    damaged = sections[2].replace(b'r 0 ', b'r 1 ', 1)
    assert damaged != sections[2]
    yield recipient(work, arch, obj, proof.replace(sections[2], damaged), cid, ARITH)

    # Calling the receiver twice makes it read 1 as a tagged zero.
    # Calling the sender twice can break its input bound on the second call;
    # predict those returns from the chosen instructions, not the promise.
    def send(x):
        return (2*x, x+1, 3*x, 2*x+1)[s]

    for slot, side, answers in [(0, 'receiver', (0, int(r in (0, 2)))),
                                (1, 'sender', (send(send(0)), send(send(1))))]:
        other, changed = redirect(path.parent/side, obj, slot, spec, order, rows)
        yield recipient(work, arch, other, proof, cid, ARITH)
        events(report, arch, label+'/'+side, changed, offsets, [order[1-slot]]*2, answers)


def receive(callers, out, snap):
    require_assertions()
    texts = client.contracts()
    client.snapshot(callers, snap/'client')
    pin(out, snap)
    names = ('Leaf.provides', 'bind', 'possible_meets', 'excludes', 'correct', 'evidence', 'serves')
    axioms = 'depends on axioms: [propext, Classical.choice, Quot.sound]'
    report = [f"'BitDelivery.{name}' {axioms}" for name in names]
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        install(work)
        for arch in client.FROZEN:
            counts = Counter()
            for key in BODIES:
                counts.update(leaf(work, snap/arch/key/'leaf', arch, IDS[key], texts[key], IDS['id']))
            for s, r in PAIRS:
                counts.update(case(work, snap, arch, s, r, texts, report))
            assert counts == dict(shown=17, usage=17, binding=26, proof=69), counts
            print(arch, 'isolated CLI', dict(counts))
    result = lean_replay('BitDelivery', snap/'client', snap, *NAMES.values())
    if result.returncode:
        print(result.stdout, result.stderr, file=sys.stderr)
        result.check_returncode()
    assert result.stdout.splitlines() == report, result.stdout
    client.pin(snap/'client')
    pin(snap)
    return result.stdout


def native(snap, arch):
    require_assertions()
    pin(snap)
    for s, r in PAIRS:
        if not wrong(s, r):
            obj = snap/arch/f'{s}{r}'/'echo.o'
            audited(obj, obj.with_suffix('.proof'), arch, IDS['id'], 3)
            print(arch, f'{s}{r}', run_scalar(arch, obj, IDS['id'], 1, 2))
    pin(snap)


if __name__ == '__main__':
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    args = sys.argv[1:]
    make = len(args) == 3 and args[0] == 'build'
    if not make and not (len(args) == 4 and args[0] == 'native' and args[3] in TARGET):
        raise SystemExit(__doc__)
    callers, out = (Path(p).resolve() for p in args[1:3])
    if make:
        build(callers, out)
    with TemporaryDirectory() as tmp:
        snap = Path(tmp)
        report = receive(callers, out, snap)
        if make:
            save(out/'binding.log', report)
            print(report, end='')
        else:
            assert report.encode() == read(out/'binding.log')
            native(snap, args[3])
