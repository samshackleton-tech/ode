"""Replace a doubling supplier with a package that delegates to a local helper.

    python3 paper/EXPERIMENTS/helper_delivery.py build CALLERS EARLIER OUT
    python3 paper/EXPERIMENTS/helper_delivery.py native CALLERS OUT ARCH

Use the outputs of contract_first.py and delivery.py as the first two inputs.
Build the four Lean imports named in HelperDelivery.lean before replay.
"""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

from contract_evidence import (HERE, audit, lean_replay, ode_canon, pinned_parts, read,
                               require_assertions, save, statement)
from contract_first import DEMAND, DEP, OFFER, NAME, contracts, frozen, relocations, stage as stage_caller
from delivery import TARGET, assemble, audited, install, pin, pin_libraries, put, recipient, run_scalar
from elf_fixture import changed

VARIANTS = ('shift', 'plus', 'reverse', 'portable')
FILES = ('x.o', 'quad.o')
# The experiment pins its inputs. The theorem does not pin implementations.
PAIRS = 'd89254b7bb041f5ddaf908c209244c86c6c002d50e982803e73dd26d6c6ecbd5'


def supply(out, arch):
    """The producer gets the doubling order, never the caller's files."""
    from comparison_placement import copy_tools, pack
    source = read(HERE.parent/'examples/delegate.ode').decode()
    prefix = source[:source.index('    for x86_64 asm')]
    portable = '''    let y = x
    join invariant together(x, x) == x + x
    return plus(x, y)
}
'''
    cases = {'plus': source, 'reverse': source.replace('{ a + b }', '{ b + a }'),
             'portable': prefix+portable, 'plain': prefix+'    return plus(x, x)\n}\n',
             'check': source.replace('place {', 'check {')}
    for case, text in cases.items():
        with TemporaryDirectory() as tmp:
            tools = Path(tmp)/'tools'
            copy_tools(tools)
            save(tools/(DEMAND+'.ocl'), contracts()[0])
            src = tools/'double.ode'
            save(src, text)
            obj, result = pack(tools, src, 'double', arch, tools/'release')
            if case in ('plain', 'check'):
                assert result['verdict'] == 'no proof found' and not obj.exists()
                stop = result['selected']
                assert stop['function'] == 'double' and stop['request'] == 'need entail'
                assert stop['pc'] == (4 if arch == 'arm64' else 3)
                guided = out/'plus'/arch
                reused = audit.pack_verified(str(src), obj, proof_from=guided/'x.o', fn_name='double',
                                             target=arch, c_abi=True, verifier='both')
                assert reused['verdict'] == 'shown' and read(obj) == read(guided/'x.o')
                audited(obj, arch, DEMAND, 2)
                print(arch, case, 'no proof found; same object, guided proof shown')
            else:
                assert result['verdict'] == 'shown' and result['contract_b32'] == DEMAND
                d = out/case/arch
                d.mkdir(parents=True)
                put(d/'x.o', read(obj))


def build(callers, earlier, out):
    pin(earlier)
    out.mkdir(parents=True)
    for arch in TARGET:
        supply(out, arch)
        leaf = out/'shift'/arch
        leaf.mkdir(parents=True)
        put(leaf/'x.o', read(earlier/'shift'/arch/'x.o'))
        obj, _, _ = frozen(callers/arch, arch)
        for variant in VARIANTS:
            assemble(out/variant/arch, obj, arch)
        assert read(leaf/'quad.o') == read(earlier/'shift'/arch/'quad.o')
    pin(earlier)


def layout(arch, variant, caller, supplier, pair):
    """The caller stays at zero. Check both relocation stages and every code byte."""
    arm, leaf = arch == 'arm64', variant == 'shift'
    start = 48 if arm else 32
    size = 8 if arm else 7
    last = (12 if arm else 11) if variant == 'portable' else 8
    nop = bytes.fromhex('1f2003d5') if arm else b'\x90'
    c, s, p = map(audit.parse_elf64, (caller, supplier, pair))
    assert all(not e['by_name'].get('.rodata') for e in (c, s, p))
    before, lib, after = [e['by_name']['.text'][0]['body'] for e in (c, s, p)]
    assert len(before)+len(nop) == start and after == before+nop+lib
    assert len(lib) == (size if leaf else 16+last)
    if not leaf:
        assert lib[size:16] == nop*((16-size)//len(nop))

    def symbols(e):
        assert e['by_name']['.symtab'][0]['info'] == len(e['symbols'])-1
        assert e['by_name']['.text'][0]['idx'] == 1
        return [(z['name'], z['value'], z['size'], z['bind'], z['type'], z['shndx']) for z in e['symbols'][1:]]

    local = [] if leaf else [('h0', 0, size)]
    roles = local+[(DEP, 0, size) if leaf else (DEP, 16, last)]
    assert symbols(s) == [(n, x, w, int(n == DEP), 2, 1) for n, x, w in roles]
    assert symbols(p) == [(n, start+x, w, 0, 2, 1) for n, x, w in roles]+[(NAME, 0, len(before), 1, 2, 1)]
    calls = ([(i, 283, 0, DEP) for i in (8, 20)] if arm else [(i, 4, -4, DEP) for i in (5, 16)])
    tail = [] if leaf else [(16+last-4, 282 if arm else 4, 0 if arm else -4, 'h0')]
    assert relocations(c) == calls
    assert (relocations(s) if s['by_name'].get('.rela.text') else []) == tail
    assert relocations(p) == calls+[(start+x, k, a, n) for x, k, a, n in tail]
    return {n: off for n, off, *_ in symbols(p)}


def trace(rows, offsets, arm):
    path = [DEP, 'h0'] if 'h0' in offsets else [DEP]
    return predict(rows, offsets, arm, NAME, (path, path))


def predict(rows, offsets, arm, caller, routes):
    """Predict events for scalar callers with the same frame and leaf callees.
    Read call and link-save sites from the instructions, not the model trace.
    """
    code = {name: [] for name in offsets}
    sites, stack = {}, {}
    for row in rows:
        if row.startswith('fn '):
            name = row[3:]
        if row.startswith('i '):
            _, start, _, ins = row.split(maxsplit=3)
            pc = int(start)
            code[name].append(pc)
            if name == caller:
                if ins.startswith('.bl ' if arm else '.call '):
                    sites[pc] = ins.split()[1]
                if arm and ins in ('.str64_sp .x30 0x0', '.ldr64_sp .x30 0x0'):
                    stack[pc] = ins.split()[0]
    events = []
    fetches = 0

    def fetch(name, pc):
        events.append(f'{4096+offsets[name]+pc}:0')

    calls = dict(zip(sites, routes, strict=True))
    assert all(sites[at] == route[0] for at, route in calls.items())
    assert list(stack.values()) == (['.str64_sp', '.ldr64_sp'] if arm else [])
    for pc in code[caller]:
        fetch(caller, pc)
        fetches += 1
        if pc in stack:
            events.append('2032:8')
        if pc in calls:
            if not arm:
                events.append('2024:8')
            for symbol in calls[pc]:
                for at in code[symbol]:
                    fetch(symbol, at)
                    fetches += 1
            if not arm:
                events.append('2024:8')
    if not arm:
        events.append('2040:8')
    return str(fetches)+' '+' '.join(events)


def bypass(work, d, arch, pair, spec, order, normal):
    """Change a relocation index only. These copies never go to a processor."""
    rel, = audit.parse_elf64(pair)['by_name']['.rela.text']
    for i, tag in enumerate(('first', 'second')):
        pos = rel['offset'] + 24*i + 12
        assert struct.unpack_from('<I', pair, pos) == (2,)
        blob = bytearray(pair)
        struct.pack_into('<I', blob, pos, 1)
        reason = NAME, 'proof of arithmetic does not show', 'arithmetic proof does not refute'
        yield recipient(work, arch, bytes(blob), OFFER, reason)
        obj = d/(tag+'.o')
        put(obj, blob)
        rows = statement.statement(spec, [(str(obj), n) for n in order])
        differences = [(x, y) for x, y in zip(normal, rows, strict=True) if x != y]
        (before, after), = differences
        assert before.startswith('i ') and after == before.replace(DEP, 'h0')
        statement.write_records(d/(tag+'.statement'), rows)


def libraries(d):
    leaf, whole = [read(d/f) for f in FILES]
    proofs = [audit.embedded_proof(audit.parse_elf64(b)) for b in (leaf, whole)]
    return leaf, proofs[0], whole, proofs[1]


def cases(work, d, arch, variant, original, expected):
    caller, obligations, right = original
    x, xp, pair, proof = libraries(d)
    leaf = variant == 'shift'
    n = 1 if leaf else 2
    audited(d/'x.o', arch, DEMAND, n)
    result = audited(d/'quad.o', arch, OFFER, n+1)
    for obj, cid in ((x, DEMAND), (pair, OFFER)):
        yield recipient(work, arch, obj, cid)
        yield recipient(work, arch, changed(obj, sh_name=0), cid, 'omission')
    yield recipient(work, arch, pair, DEMAND, 'contract hash mismatch')
    other = audit.rename_elf_symbol(pair, NAME, NAME[:-1]+'q')
    yield recipient(work, arch, other, OFFER, 'does not match canonical contract hash symbol')
    prefix = proof[:proof.index(('for '+NAME).encode())]
    yield recipient(work, arch, changed(pair, body=prefix), OFFER,
                    (NAME, 'no proof section', 'no proof section'))

    order, private, left = audit.split_proof_bundle(xp)
    names, joined, raw = audit.split_proof_bundle(proof)
    order = order or [DEP]
    assert order == ([DEP] if leaf else ['h0', DEP]) and names == order+[NAME]
    need, offer = contracts()
    lib = ode_canon.bind_symbol(need, DEP)
    assert joined == private+('\n' if private else '')+lib and raw == left+right
    spec = ode_canon.bind_symbol(offer, NAME)+'\n'+joined
    rows = statement.statement(lib+'\n'+private, [(str(d/'x.o'), name) for name in order])
    full = statement.statement(spec, [(str(d/'quad.o'), name) for name in names])
    old = statement.records(obligations)
    defs = [l for l in rows if l.startswith('def ')]
    body = rows[:len(rows)-len(defs)]
    cut = old.index('fn '+NAME)
    assert [l for l in body[body.index('fn '+DEP):] if not l.startswith('i ')] == old[:cut]
    assert len(defs) == int(not leaf) and full == body+old[cut:]+defs
    statement.write_records(d/'x.statement', rows)
    statement.write_records(d/'quad.statement', full)
    put(d/'s.proof', left)
    put(d/'raw.proof', raw)
    offsets = layout(arch, variant, caller, x, pair)
    label = variant+'/'+arch
    expected.append(f'closed {label} '+trace(full, offsets, arch == 'arm64'))
    print(label, result['coverage']['instructions'], result['coverage']['text_bytes'],
          'object', len(pair), 'proof', len(proof), 'records', len(raw))
    if leaf:
        return
    expected.extend([f'extra {label}', f'bypass {label}/first 2', f'bypass {label}/second 3'])
    yield from bypass(work, d, arch, pair, spec, names, full)

    # Keep all instructions. Break the local contract, its definition,
    # one proof step or the equality carried to the tail jump.
    short = 'need spec', 'proof ended early'
    expr = b'    b + a' if variant == 'reverse' else b'    a + b'
    for before, after, why in (
        (b'together(a, b)', b'together(a, a)', ('h0', *short)),
        (expr, b'    a + a', ('h0', *short)),
        (b't open 0', b't open 8', ('h0', 'no such use', 'out of range')),
        (b'(bin + (name a0) (name a0))', b'(name a0)', (DEP, *short)),
    ):
        assert before in proof
        yield recipient(work, arch, changed(pair, body=proof.replace(before, after, 1)), OFFER, why)

    if variant == 'plus':
        # A check must prove the equation but does not carry it forward.
        marker = ('for '+DEP+'\n').encode()
        prefix, tail = xp.split(marker)
        start = prefix+marker
        join, fact, keep, step = tail.splitlines(keepends=True)
        assert join.startswith(b'join ') and keep.startswith(b'keep ') and step == b't open 0\n'
        probe = start+join.replace(b'join ', b'check ')+fact+step
        for attempt in (start, probe):
            yield recipient(work, arch, changed(x, body=attempt), DEMAND, (DEP, 'need entail', 'proof ended early'))
        yield recipient(work, arch, changed(x, body=start+step), DEMAND,
                        (DEP, 'a proof of arithmetic is expected', 'expected arithmetic proof'))


def stage(out, snap, choices, expected):
    """Pin a separate copy of each proof-carrying object for one study."""
    require_assertions()
    paths = []
    for arch, variants in choices.items():
        for variant in variants:
            folder = Path(variant)/arch
            (snap/folder).mkdir(parents=True)
            for f in FILES:
                paths.append(folder/f)
                put(snap/folder/f, read(out/folder/f))
    return pin_libraries(snap, paths, expected)


def receive(callers, out, snap):
    """Reconstruct the Lean inputs only from the frozen caller and the new pairs."""
    sums = stage(out, snap, {arch: VARIANTS for arch in TARGET}, PAIRS)
    expected = []
    client = snap/'client'
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        install(work)
        for arch in ('x86_64', 'arm64'):
            original = stage_caller(callers, arch, client)
            assert frozen(client/arch, arch) == original
            expected.append('caller '+arch)
            counts = Counter()
            for label in VARIANTS:
                counts.update(cases(work, snap/label/arch, arch, label, original, expected))
            assert counts == dict(shown=8, omission=8, binding=8, proof=25), counts
            print(arch, 'isolated CLI', dict(counts))
            for f in FILES:
                a, p = pinned_parts(read(snap/'plus'/arch/f))
                b, q = pinned_parts(read(snap/'reverse'/arch/f))
                assert a == b and p != q, f
            for f in ('s.proof', 'raw.proof', 'x.statement', 'quad.statement'):
                same = read(snap/'plus'/arch/f) == read(snap/'reverse'/arch/f)
                assert same == (f in ('s.proof', 'raw.proof')), f
    p = lean_replay('HelperDelivery', DEP, NAME, client, snap)
    if p.returncode:
        print(p.stdout, p.stderr, file=sys.stderr)
        p.check_returncode()
    thms = ('independent', 'domain', 'compare', 'output', 'wrong', 'works', 'above', 'extra', 'assembled', 'shared')

    def line(thm):
        axioms = 'propext, Quot.sound' if thm in ('compare', 'extra') else 'propext, Classical.choice, Quot.sound'
        return f"'HelperDelivery.{thm}' depends on axioms: [{axioms}]"

    assert p.stdout.splitlines() == [line(t) for t in thms]+expected, p.stdout
    assert all(sha256(read(snap/rel)).hexdigest() == h for rel, h in sums.items())
    return p.stdout


def native(snap, arch, variants):
    require_assertions()
    for label in variants:
        obj = snap/label/arch/'quad.o'
        print(arch, label, run_scalar(arch, obj, OFFER, 4, 2**62))


if __name__ == '__main__':
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    _, command, folder, a, b = sys.argv
    callers = Path(folder).resolve()
    if command == 'build':
        out = Path(b).resolve()
        build(callers, Path(a).resolve(), out)
        with TemporaryDirectory() as tmp:
            report = receive(callers, out, Path(tmp))
        save(out/'binding.log', report)
        print(report, end='')
    elif command == 'native' and b in TARGET:
        with TemporaryDirectory() as tmp:
            snap = Path(tmp)
            report = receive(callers, Path(a).resolve(), snap)
            assert report == read(Path(a)/'binding.log').decode()
            native(snap, b, VARIANTS)
    else:
        raise SystemExit(__doc__)
