"""Bind the saved unit counters and index suppliers. No proof discovery.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_delivery.py build REF CALLERS SUPPLIERS NEW_DIRECTORY
    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_delivery.py native SUPPLIERS DIRECTORY ARCH

The first command needs the same reference as count_client.py. The second
runs only the original pairs after auditing for the local target.
"""
from collections import Counter
from itertools import product
import os
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

from bit_delivery import binding, pair, store
import blake_stream
from contract_evidence import CORE, audit, lean_replay, read, require_assertions, save, statement
import count_client as client
import count_index as supplier
from delivery import TARGET, audited, combine, install, recipient, run_words
from helper_delivery import predict

PAIRS = '1f462de10e42453dda0f61e5f377dfff844b71f5a3e04b661f5d24b73daadb52'
LIMIT = 2**64


def assemble(callers, suppliers, out):
    client.pin(callers)
    supplier.pin(suppliers)
    out.mkdir(parents=True)
    for arch, d, method in product(client.ARCHES, client.IDS, supplier.METHODS):
        path = Path(arch)/str(d)/method
        obj, _, proof = client.files(callers/path.parent)
        need, offer = client.IDS[d]
        parts = [(need, *pair(suppliers/path/'leaf')), (offer, read(obj), read(proof))]
        store(out/path/'count', *combine(arch, parts))
    supplier.pin_pairs(out, 'count', PAIRS)
    client.pin(callers)
    supplier.pin(suppliers)


def cases(work, arch, obj, proof, order, sections, d, other):
    """Vary expectations, local promises, evidence and bindings separately."""
    dep, name = order
    leaf, caller = sections
    elf = audit.parse_elf64(obj)
    assert elf['target'] == TARGET[arch][0]
    need, cid = client.IDS[d]
    direct = leaf == f'for {dep}\n'.encode()
    arithmetic = 'proof of arithmetic does not show', 'arithmetic proof does not refute'

    def test(data, reason, binary=obj):
        return recipient(work, arch, binary, data, cid, reason)

    yield test(proof, None)
    yield test(None, None)
    yield recipient(work, arch, obj, proof, need, 'contract hash mismatch')
    yield test(proof.replace(b'order: '+dep.encode(), b'order: other'), 'local function set mismatch')
    for symbol, section in zip(order, sections, strict=True):
        assert proof.count(section) == 1
        yield test(proof.replace(section, b''), (symbol, 'no proof section', 'no proof section'))
    changed = caller.replace(b'r 0 ', b'r 1 ', 1)
    assert changed != caller
    yield test(proof.replace(caller, changed), (name, *arithmetic))
    swap = ('proof says more',)*2 if direct else ('need branch', 'proof ended early')
    yield test(other, (dep, *swap))

    # Keep all the instructions, the exported claim and all the raw steps.
    bound = b'u64<0..18446744073709551615>'
    assert proof.count(bound) == 1
    yield test(proof.replace(bound, b'u64<0..18446744073709551614>'), (name, *arithmetic))
    wide = None if direct else (dep, 'proof of arithmetic is expected', 'expected arithmetic proof')
    yield test(proof.replace(bound, b'u64'), wide)
    yield test(proof.replace(bound, b'trace '+bound), (name, 'trace depend', 'trace arg'))
    shift, wrong = (b'>> 6', b'>> 10') if d == 64 else (b'>> 10', b'>> 6')
    assert proof.count(shift) == 1
    reason = ('need entail', 'proof ended early') if direct else arithmetic
    yield test(proof.replace(shift, wrong), (dep, *reason))

    # The following two copies stay out of the native harness.
    rel, = elf['by_name']['.rela.text']
    pos = rel['offset'] + 12
    assert struct.unpack_from('<I', obj, pos) == (1,)
    redirected = obj[:pos] + struct.pack('<I', 2) + obj[pos+4:]
    yield test(proof, (name, 'not a function shown before', 'has not been verified'), redirected)
    text, = elf['by_name']['.text']
    pad = text['offset'] + elf['symbols'][2]['size']
    assert obj[pad] != 0
    yield test(proof, 'extra non-NOP bytes', obj[:pad]+bytes(1)+obj[pad+1:])


def receive(callers, suppliers, out, stage):
    """Compare whole assemblies and the separate deductions in a fresh directory."""
    saved, leaves, pairs = stage/'client', stage/'index', stage/'pairs'
    client.pin(callers, saved)
    client.inspect(saved)
    supplier.pin_pairs(out, 'count', PAIRS, pairs)
    texts = client.contracts()
    traces, counts = {}, Counter()
    with TemporaryDirectory() as tmp:
        tools = Path(tmp)
        install(tools)
        supplier.receive(suppliers, leaves, tools)
        for arch, d, method in product(client.ARCHES, client.IDS, supplier.METHODS):
            rel = Path(arch)/str(d)/method
            caller = client.files(saved/rel.parent)
            leaf = leaves/rel/'leaf'
            path = pairs/rel/'count'
            obj, proof = pair(path)
            order = list(client.names(d))
            width, calls = (56, [(32, 64)]) if arch == 'arm64' else (49, [(30, 64)])
            offsets, _, rows, sections = binding(arch, path, caller, [leaf], order, texts[d], width, calls)
            statement.write_records(path.with_suffix('.statement'), rows)
            alt = 'end' if method == 'direct' else 'direct'
            other = read(pairs/rel.parent/alt/'count.proof')
            counts.update(cases(tools, arch, obj, proof, order, sections, d, other))
            trace = predict(rows, offsets, arch == 'arm64', order[1], [[order[0]]])
            traces[rel] = trace
            print(rel, 'object', len(obj), 'proof', len(proof), 'raw bytes', sum(map(len, sections)))
    assert counts == dict(shown=12, usage=8, binding=24, proof=68), counts
    print('count audits', dict(counts))
    symbols = [s for d in client.IDS for s in client.names(d)]
    p = lean_replay('CountDelivery', saved, leaves, pairs, *symbols)
    if p.returncode:
        print(p.stdout, p.stderr, file=sys.stderr)
        p.check_returncode()
    names = ('agreement', 'bind', 'serves', 'exchange')
    expected = [f"'CountDelivery.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
    expected.extend(f'closed {path} {trace}' for path, trace in traces.items())
    assert p.stdout.splitlines() == expected, p.stdout
    for a, b in product(traces, repeat=2):
        assert (traces[a] == traces[b]) == (a.parts[0] == b.parts[0] and a.name == b.name)
    client.pin(saved)
    supplier.pin(leaves)
    supplier.pin_pairs(pairs, 'count', PAIRS)
    return p.stdout


def lengths(d):
    """Include whole neighborhoods at zero and at the top, and the sides of each power of two."""
    xs = set(range(2*d+2)) | set(range(LIMIT-2*d-1, LIMIT))
    for k in range(65):
        for center in (2**k, LIMIT-2**k):
            xs.update(n for n in (center-1, center, center+1) if 0 <= n < LIMIT)
    assert {0, d-1, d, d+1, LIMIT-d, LIMIT-d+1, LIMIT-1} <= xs
    return sorted(xs)


def native(suppliers, out, arch):
    """Use integer division with a remainder as an independent oracle."""
    with TemporaryDirectory() as tmp:
        leaves, pairs = Path(tmp)/'index', Path(tmp)/'pairs'
        supplier.pin(suppliers, leaves)
        supplier.pin_pairs(out, 'count', PAIRS, pairs)
        for d, method in product(client.IDS, supplier.METHODS):
            path = Path(arch)/str(d)/method
            xs = lengths(d)
            indices = sorted({max(x, 1)-1 for x in xs})
            assert indices[0] == 0 and indices[-1] == LIMIT-2
            index = [(i, i//d) for i in indices]
            counts = [(n, max(1, n//d + (n % d != 0))) for n in xs]
            need, offer = client.IDS[d]
            for p, cid, size, checks in [(leaves/path/'leaf', need, 1, index),
                                         (pairs/path/'count', offer, 2, counts)]:
                obj = p.with_suffix('.o')
                audited(obj, p.with_suffix('.proof'), arch, cid, size)
                print(path, p.name, run_words(arch, obj, cid, checks))
        supplier.pin(leaves)
        supplier.pin_pairs(pairs, 'count', PAIRS)


if __name__ == '__main__':
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    args = sys.argv[1:]
    if len(args) == 5 and args[0] == 'build':
        ref, callers, suppliers, out = (Path(p).resolve() for p in args[1:])
        supplier.prepare(ref)
        blake_stream.build(CORE, 'CountIndex')
        assemble(callers, suppliers, out)
        with TemporaryDirectory() as tmp:
            result = receive(callers, suppliers, out, Path(tmp))
            save(out/'binding.log', result)
            print(result, end='')
    elif len(args) == 4 and args[0] == 'native' and args[3] in TARGET:
        native(Path(args[1]).resolve(), Path(args[2]).resolve(), args[3])
    else:
        raise SystemExit(__doc__)
